"""Bound the certificate objective for a supplied rational matrix.

Run directly for the worked example, or supply a JSON file. Fields are
matrix (list of rows), epsilon, eta, and price (a nonnegative confidence
price L). Use integers or strings such as "1/8" for exact rational inputs.
"""

import argparse
import json
from fractions import Fraction
from pathlib import Path


def bounds(matrix, epsilon, eta, price):
    """Return exact bounds on inf_x(K_x + price H_x) for n,m >= 2."""
    board = [[Fraction(value) for value in row] for row in matrix]
    n = len(board)
    m = len(board[0]) if board else 0
    if min(n, m) < 2 or any(len(row) != m for row in board):
        raise ValueError("matrix must be rectangular with both dimensions at least two")
    epsilon, eta, price = map(Fraction, (epsilon, eta, price))
    if min(epsilon, eta) <= 0 or price < 0:
        raise ValueError("epsilon and eta must be positive, and price nonnegative")

    rows = [row[0] for row in board]
    cols = board[0]
    best_row = max(range(n), key=rows.__getitem__)
    best_col = min(range(m), key=cols.__getitem__)
    residual = max(abs(board[i][j] - rows[i] - cols[j] + board[0][0])
                   for i in range(n) for j in range(m))
    row_gaps = [rows[best_row] - rows[i] for i in range(n) if i != best_row]
    col_gaps = [cols[j] - cols[best_col] for j in range(m) if j != best_col]
    footprint = n + m - 1
    relaxed = epsilon + 2 * residual
    lower = footprint + price * eta**2 / 2 * sum(
        1 / (relaxed + gap)**2 for gap in row_gaps + col_gaps
    )
    # Every exact saddle has all slacks >= epsilon.
    upper = n * m + price * eta**2 * (n + m) / epsilon**2
    pivot = board[best_row][best_col]
    slacks = [epsilon + pivot - board[i][best_col] for i in range(n) if i != best_row]
    slacks += [epsilon - pivot + board[best_row][j] for j in range(m) if j != best_col]
    strict = min(slacks) > 0
    if strict:
        pure = footprint + price * eta**2 * sum(1 / slack**2 for slack in slacks)
        upper = min(upper, pure)
    return {"lower": lower, "upper": upper, "residual": residual,
            "candidate": [best_row, best_col], "strict": strict}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", nargs="?", type=Path, help="JSON file with rational inputs")
    path = parser.parse_args().input
    if path:
        data = json.loads(path.read_text(encoding="utf-8"), parse_float=Fraction)
    else:
        data = {"matrix": [[0, 4], [-3, "9/8"], [-3, 1]],
                "epsilon": 1, "eta": 1, "price": 4}
    print(json.dumps(bounds(**data), indent=2, default=str))


if __name__ == "__main__":
    main()
