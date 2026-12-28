#!/usr/bin/env python3
"""Independent stdlib-only verifier for all Witness/v2 YAML files in witnesses/.

Checks for every file:
  - exact unit basis vectors (u·u = 1)
  - closed containment inside [0, side] × [0, side]
  - pairwise disjoint interiors via separating axis theorem
Handles both rational witnesses and Q(sqrt(2)) algebraic-number-field witnesses.
"""

import glob
import os
import re
import sys
from fractions import Fraction


def parse_simple_witness(path: str):
    with open(path) as f:
        text = f.read()
    m_n = re.search(r"^  n:\s*(\d+)\s*$", text, re.M)
    n = int(m_n.group(1))
    m_kind = re.search(r"^    kind:\s*(\S+)\s*$", text, re.M)
    kind = m_kind.group(1)
    m_side = re.search(r"^  side:\s*(.+)$", text, re.M)
    side_raw = m_side.group(1).strip()
    squares = []
    block = text.split("\n  squares:\n", 1)[1]
    for entry in re.split(r"\n    - id:\s*", "\n" + block)[1:]:
        mc = re.search(r"center:\s*(.+)", entry)
        mb = re.search(r"basis:\s*(.+)", entry)
        c_raw = mc.group(1).strip()
        b_raw = mb.group(1).strip()
        squares.append((c_raw, b_raw))
    assert len(squares) == n, f"{path}: expected {n} squares, got {len(squares)}"
    return n, kind, side_raw, squares


def parse_pair(s: str):
    parts = re.findall(r"'([^']+)'", s)
    assert len(parts) == 2, f"expected 2 quoted values in {s}"
    return (Fraction(parts[0]), Fraction(parts[1]))


def parse_q2_pair(s: str):
    parts = re.findall(r"'([^']+)'", s)
    assert len(parts) == 4, f"expected 4 quoted values in {s}"
    return ((Fraction(parts[0]), Fraction(parts[1])), (Fraction(parts[2]), Fraction(parts[3])))


def q2_add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def q2_sub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def q2_mul(x, y):
    return (x[0] * y[0] + 2 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def q2_le(x, y):
    a, b = y[0] - x[0], y[1] - x[1]
    if a >= 0 and b >= 0:
        return True
    if a <= 0 and b <= 0:
        return False
    if a >= 0 and b < 0:
        return a * a >= 2 * b * b
    return 2 * b * b >= a * a


def check_rational(path, n, side_raw, squares):
    side = Fraction(side_raw.strip("'"))
    polys = []
    for idx, (c_raw, b_raw) in enumerate(squares):
        cx, cy = parse_pair(c_raw)
        ux, uy = parse_pair(b_raw)
        assert ux * ux + uy * uy == 1, f"{path}: square {idx + 1} non-unit basis"
        vx, vy = -uy, ux
        hx, hy = ux / 2, uy / 2
        wx, wy = vx / 2, vy / 2
        pts = [
            (cx - hx - wx, cy - hy - wy),
            (cx + hx - wx, cy + hy - wy),
            (cx + hx + wx, cy + hy + wy),
            (cx - hx + wx, cy - hy + wy),
        ]
        for x, y in pts:
            assert 0 <= x <= side and 0 <= y <= side, f"{path}: square {idx + 1} outside box"
        polys.append((pts, (ux, uy), (vx, vy)))
    for i in range(n):
        pi, ui, vi = polys[i]
        for j in range(i + 1, n):
            pj, uj, vj = polys[j]
            ok = False
            for ax in (ui, vi, uj, vj):
                di = [ax[0] * x + ax[1] * y for x, y in pi]
                dj = [ax[0] * x + ax[1] * y for x, y in pj]
                if max(di) <= min(dj) or max(dj) <= min(di):
                    ok = True
                    break
            assert ok, f"{path}: overlap between squares {i + 1} and {j + 1}"
    return f"rational side={float(side):.15f}"


def check_q2(path, n, side_raw, squares):
    side = parse_pair(side_raw)
    zero = (Fraction(0), Fraction(0))
    one = (Fraction(1), Fraction(0))
    half = (Fraction(1, 2), Fraction(0))
    polys = []
    for idx, (c_raw, b_raw) in enumerate(squares):
        cx, cy = parse_q2_pair(c_raw)
        ux, uy = parse_q2_pair(b_raw)
        assert q2_add(q2_mul(ux, ux), q2_mul(uy, uy)) == one, f"{path}: square {idx + 1} non-unit basis"
        vx, vy = (-uy[0], -uy[1]), ux
        hx, hy = q2_mul(ux, half), q2_mul(uy, half)
        wx, wy = q2_mul(vx, half), q2_mul(vy, half)
        pts = [
            (q2_sub(q2_sub(cx, hx), wx), q2_sub(q2_sub(cy, hy), wy)),
            (q2_sub(q2_add(cx, hx), wx), q2_sub(q2_add(cy, hy), wy)),
            (q2_add(q2_add(cx, hx), wx), q2_add(q2_add(cy, hy), wy)),
            (q2_add(q2_sub(cx, hx), wx), q2_add(q2_sub(cy, hy), wy)),
        ]
        for x, y in pts:
            assert q2_le(zero, x) and q2_le(x, side) and q2_le(zero, y) and q2_le(y, side), (
                f"{path}: square {idx + 1} outside box"
            )
        polys.append((pts, (ux, uy), (vx, vy)))
    for i in range(n):
        pi, ui, vi = polys[i]
        for j in range(i + 1, n):
            pj, uj, vj = polys[j]
            ok = False
            for ax in (ui, vi, uj, vj):
                di = [q2_add(q2_mul(ax[0], x), q2_mul(ax[1], y)) for x, y in pi]
                dj = [q2_add(q2_mul(ax[0], x), q2_mul(ax[1], y)) for x, y in pj]
                if all(q2_le(a, b) for a in di for b in dj) or all(q2_le(b, a) for a in di for b in dj):
                    ok = True
                    break
            assert ok, f"{path}: overlap between squares {i + 1} and {j + 1}"
    return f"Q(sqrt(2)) side={side[0]} + ({side[1]})*sqrt(2)"


def main():
    repo_root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    files = sorted(glob.glob(os.path.join(repo_root, "witnesses", "n-*.yaml")))
    assert files, "No witness files found"
    for path in files:
        n, kind, side_raw, squares = parse_simple_witness(path)
        if kind == "rational":
            info = check_rational(path, n, side_raw, squares)
        elif kind == "algebraic-number-field":
            info = check_q2(path, n, side_raw, squares)
        else:
            raise ValueError(f"Unsupported scalar kind {kind} in {path}")
        print(f"OK {os.path.basename(path)} (n={n:3d}): {info}")
    print(f"\nAll {len(files)} witnesses verified cleanly.")


if __name__ == "__main__":
    main()
