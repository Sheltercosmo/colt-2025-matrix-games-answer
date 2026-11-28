"""A common fixed-confidence learner for noisy matrix games, with a deterministic query cap.

Call learn(n, m, sample, epsilon=..., eta=..., delta=...). Each call to
sample(i,j) must return an independent observation from that cell's fixed
law, with the specified common sub-Gaussian scale eta. Finite floats are
interpreted as their exact represented values. The guarantee concerns the
law of the values the callback actually returns.

The row player maximizes. Results use Fraction probabilities so feasibility
and empirical gap checks are exact. SciPy, if installed, only accelerates the
fallback's empirical game solve. No matrix or structural promise is input.

Example with a noiseless (hence 1-sub-Gaussian) sampling oracle:

    >>> board = [[5, 13], [-3, 5]]
    >>> answer = learn(2, 2, lambda i, j: board[i][j],
    ...                epsilon=1, eta=1, delta=Q(1, 10))
    >>> answer.route, answer.queries
    ('pure certificate', 96)
"""

from dataclasses import dataclass
from fractions import Fraction as Q


@dataclass(frozen=True)
class Recommendation:
    row: tuple
    column: tuple
    queries: int
    epochs: int
    route: str


def _log_bound(x):
    """ceil(log2(x)) for x >= 1, using exact integer comparisons."""
    a, b = x.numerator, x.denominator
    exponent = max(0, a.bit_length() - b.bit_length())
    return exponent + int((b << exponent) < a)


def _unit(size, at):
    return tuple(Q(i == at) for i in range(size))


def _anchor(count, observe, maximize, scale, epsilon):
    if count == 1:
        return 0
    totals = {i: Q(0) for i in range(count)}
    t, previous = 1, 0
    while True:
        for i in totals:
            totals[i] += sum(observe(i) for _ in range(t - previous))
        leader = (max if maximize else min)(totals, key=totals.get)
        radius_sq = 2 * scale / t
        if radius_sq <= epsilon**2 / 256:
            return leader
        totals = {i: v for i, v in totals.items()
                  if (v - totals[leader])**2 <= 4 * t**2 * radius_sq}
        if len(totals) == 1:
            return leader
        previous, t = t, 2 * t


def _validate(n, m, i, j, pull, scale, epsilon):
    # Each competitor has its own independent differences; even the shared
    # candidate payoff is resampled once for each member of each pair.
    active = {('row', k): Q(0) for k in range(n) if k != i}
    active.update({('col', k): Q(0) for k in range(m) if k != j})
    t, previous = 1, 0
    while active:
        for side, k in list(active):
            gain = active[side, k]
            for _ in range(t - previous):
                if side == 'row':
                    gain += pull(k, j) - pull(i, j)
                else:
                    gain += pull(i, j) - pull(i, k)
            room = t * epsilon - gain
            if room >= 0 and room**2 >= 4 * t * scale:
                del active[side, k]
            else:
                active[side, k] = gain
        previous, t = t, 2 * t


def _gap(board, p, q):
    max_row = max(sum(x * y for x, y in zip(row, q)) for row in board)
    min_col = min(sum(p[i] * board[i][j] for i in range(len(p))) for j in range(len(q)))
    return max_row - min_col


def _lp_proposal(board):
    """Try two floating-point security LPs. A caller checks their output."""
    try:
        import numpy as np
        from scipy.optimize import linprog
    except ImportError:
        return None
    try:
        low = min(min(row) for row in board)
        span = max(max(row) for row in board) - low
        if span == 0:
            return _unit(len(board), 0), _unit(len(board[0]), 0)
        matrix = np.array([[float((x - low) / span) for x in row] for row in board])

        def solve(mat):
            n, m = mat.shape
            result = linprog(np.r_[np.zeros(n), -1.0],
                             A_ub=np.column_stack((-mat.T, np.ones(m))), b_ub=np.zeros(m),
                             A_eq=[np.r_[np.ones(n), 0.0]], b_eq=[1.0],
                             bounds=[(0, None)] * n + [(None, None)], method="highs")
            if not result.success:
                return None
            weights = [max(Q(0), Q(float(v))) for v in result.x[:n]]
            mass = sum(weights)
            return tuple(v / mass for v in weights) if mass else None

        p, q = solve(matrix), solve(-matrix.T)
        return (p, q) if p is not None and q is not None else None
    except (ValueError, ArithmeticError):
        return None


def _project(z):
    """Euclidean projection onto the simplex, by its threshold formula."""
    running = Q(0)
    for k, x in enumerate(sorted(z, reverse=True), start=1):
        running += x
        candidate = (running - 1) / k
        if x <= candidate:
            break
        threshold = candidate
    return [max(Q(0), x - threshold) for x in z]


def _empirical_pair(board, epsilon):
    n, m = len(board), len(board[0])
    proposed = _lp_proposal(board)
    if proposed is not None and _gap(board, *proposed) <= epsilon / 2:
        return proposed
    low = min(min(row) for row in board)
    span = max(max(row) for row in board) - low
    if span <= epsilon / 2:
        return _unit(n, 0), _unit(m, 0)
    # Projected ascent against a minimizing pure best response. With step s
    # and column norms <= sqrt(n)*span, the average duality gap is at most
    # 1/(s*t) + s*n*span^2/2. Thus the checks at powers of two must succeed.
    mat = [[x - low for x in row] for row in board]
    step = epsilon / (2 * n * span**2)
    p, total, counts = [Q(1, n)] * n, [Q(0)] * n, [0] * m
    t = 0
    while True:
        t += 1
        j = min(range(m), key=lambda j: sum(p[i] * mat[i][j] for i in range(n)))
        total = [v + x for v, x in zip(total, p)]
        counts[j] += 1
        if t & (t - 1) == 0:
            p_bar, q_bar = tuple(v / t for v in total), tuple(Q(v, t) for v in counts)
            if _gap(board, p_bar, q_bar) <= epsilon / 2:
                return p_bar, q_bar
        p = _project([x + step * mat[i][j] for i, x in enumerate(p)])


class _EpochEnded(Exception):
    pass


class _UniformReady(Exception):
    pass


def learn(n, m, sample, *, epsilon, eta, delta):
    """Return a globally valid recommendation; charge every call to sample."""
    epsilon, eta, delta = map(Q, (epsilon, eta, delta))
    if not isinstance(n, int) or not isinstance(m, int) or min(n, m) < 1:
        raise ValueError("n and m must be positive integers")
    if epsilon <= 0 or eta <= 0 or not 0 < delta < 1:
        raise ValueError("require epsilon, eta > 0 and 0 < delta < 1")
    if n == m == 1:
        return Recommendation(_unit(1, 0), _unit(1, 0), 0, 0, "singleton")
    k = 128 * eta**2 * _log_bound(4 * n * m / delta) / epsilon**2
    draws_per_cell = -(-k.numerator // k.denominator)
    totals = [[Q(0)] * m for _ in range(n)]
    uniform_draws, epoch = 0, 0
    while True:
        budget = (n + m) << epoch
        stages = budget.bit_length()
        scale = eta**2 * _log_bound(64 * (n + m) * stages * (epoch + 1)**2 / delta)
        used = 0

        def pull(i, j):
            nonlocal used, uniform_draws
            if used == budget:
                raise _EpochEnded
            used += 1
            value = Q(sample(i, j))
            a, b = divmod(uniform_draws % (n * m), m)
            totals[a][b] += Q(sample(a, b))
            uniform_draws += 1
            if uniform_draws == n * m * draws_per_cell:
                raise _UniformReady
            return value

        try:
            i = _anchor(n, lambda i: pull(i, 0), True, scale, epsilon)
            j = _anchor(m, lambda j: pull(0, j), False, scale, epsilon)
            _validate(n, m, i, j, pull, scale, epsilon)
            return Recommendation(_unit(n, i), _unit(m, j), 2 * uniform_draws,
                                  epoch + 1, "pure certificate")
        except _EpochEnded:
            epoch += 1
        except _UniformReady:
            empirical = [[v / draws_per_cell for v in row] for row in totals]
            p, q = _empirical_pair(empirical, epsilon)
            return Recommendation(p, q, 2 * uniform_draws, epoch + 1, "uniform fallback")
