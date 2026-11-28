"""Regression checks for the exact certificate bracket and the sampling oracle."""
import sys
from fractions import Fraction as Q
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "examples"))
import anchored_equilibrium as anchored
from certificate_bounds import bounds


def check_oracle(board, expected_route):
    queries = 0

    def observe(i, j):
        nonlocal queries
        queries += 1
        return board[i][j]

    with patch.object(anchored, "_lp_proposal", return_value=None):
        answer = anchored.learn(len(board), len(board[0]), observe,
                                epsilon=1, eta=1, delta=Q(1, 10))
    assert answer.queries == queries and answer.route == expected_route
    for weights in (answer.row, answer.column):
        assert sum(weights) == 1 and min(weights) >= 0
    assert anchored._gap(board, answer.row, answer.column) <= 1
    return answer


worked = [[0, 4], [-3, Q(9, 8)], [-3, 1]]
result = bounds(worked, epsilon=1, eta=1, price=4)
assert (result["residual"], result["lower"], result["upper"]) == (
    Q(1, 8), Q(547268, 127449), Q(233, 50))
assert result["strict"] and result["candidate"] == [0, 0]
translated = [[x + 100 for x in row] for row in worked]
assert result == bounds(translated, 1, 1, 4)
# A flat board has tied maximizers and minimizers. The gain-precision lower
# bound on a 2-by-2 flat board is attained by its uniform mixed pair.
flat = bounds([[0, 0], [0, 0]], 1, 1, 1)
assert flat["residual"] == 0 and (flat["lower"], flat["upper"]) == (4, 5)
# A bad pure proposal still gives a finite rigorous upper bound via a saddle.
cycle = [[1, -1], [-1, 1]]
mixed = bounds(cycle, 1, 1, 4)
assert not mixed["strict"] and mixed["upper"] == 20
pure = check_oracle([[5, 13], [-3, 5]], "pure certificate")
assert pure.row == pure.column == (1, 0)
fallback = check_oracle(cycle, "uniform fallback")
assert anchored._gap(cycle, fallback.row, fallback.column) <= Q(1, 2)
print("Checked rational bounds, ties, translation, both report paths and query accounting.")
