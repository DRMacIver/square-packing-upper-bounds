# Square Packing Upper Bounds (Lean 4)

Standalone Lean 4 (pure kernel) proofs and companion `Witness/v2` coordinate files tightening **27 verified upper bounds** in [`jlevy/squares`](https://github.com/jlevy/squares) (checked against commit [`ac303ae4`](https://github.com/jlevy/squares/tree/ac303ae4aff3e0636fd167351096d3ccdecbae0a)):

- **4 exact rational packings** (`n = 50, 171, 198, 230`), attaining the exact reported rational sides (`53/7`, `95/7`, `102/7`, `643/41`).
- **13 exact `ℚ(√2)` algebraic packings** (`n = 104, 125, 149, 150, 170, 174, 201, 203, 231, 233, 257, 265, 296`), stated directly in terms of `Real.sqrt 2` (including `n = 150` at `5 + 11√2/2`, improving the rounded verified bound by `7.23 × 10⁻¹⁵`).
- **10 tightened exact rational packings** (`n = 28, 39, 41, 53, 55, 71, 107, 151, 205, 235`), strictly below the previous padded/regularized verified ceilings by `10⁻¹⁹` to `10⁻³⁷`.

Every proof is checked by Lean's kernel via `decide +kernel` (no `native_decide`, no `sorry`, no custom axioms) and depends only on the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`.

## Summary of results

| `n` | Kind | Proved side | Previous verified (`ac303ae4`) | Improvement | Original credit | Lean proof | Witness |
| ---: | --- | --- | --- | --- | --- | --- | --- |
| 28 | `rational-tightened` | `5.824444616674059...` | `5.82444461667406` | `-5.824e-20` | David Ellsworth | [`N028.lean`](SquarePacking/Cases/N028.lean) | [`n-028.yaml`](witnesses/n-028.yaml) |
| 39 | `rational-tightened` | `6.810722083068649...` | `6.81072208306865` | `-6.811e-20` | Thomas Schadt | [`N039.lean`](SquarePacking/Cases/N039.lean) | [`n-039.yaml`](witnesses/n-039.yaml) |
| 41 | `rational-tightened` | `6.926693094468802...` | `6.92669309446881` | `-1.748e-36` | Thomas Schadt | [`N041.lean`](SquarePacking/Cases/N041.lean) | [`n-041.yaml`](witnesses/n-041.yaml) |
| 50 | `exact-rational` | `7 + 4/7` | `7.57142857142858` | `-1.429e-36` | Thomas Schadt | [`N050.lean`](SquarePacking/Cases/N050.lean) | [`n-050.yaml`](witnesses/n-050.yaml) |
| 53 | `rational-tightened` | `7.822875655532295...` | `7.82287565553230` | `-4.506e-36` | David W. Cantrell / David Ellsworth | [`N053.lean`](SquarePacking/Cases/N053.lean) | [`n-053.yaml`](witnesses/n-053.yaml) |
| 55 | `rational-tightened` | `7.945771007503913...` | `7.94577100750392` | `-7.946e-20` | Thomas Schadt / David Ellsworth | [`N055.lean`](SquarePacking/Cases/N055.lean) | [`n-055.yaml`](witnesses/n-055.yaml) |
| 71 | `rational-tightened` | `8.944071557570316...` | `8.94407155757032` | `-1.943e-36` | Thomas Schadt | [`N071.lean`](SquarePacking/Cases/N071.lean) | [`n-071.yaml`](witnesses/n-071.yaml) |
| 104 | `exact-sqrt2` | `10 + sqrt(2)/2` | `10.70710678118655` | `-1.071e-19` | Kingbird | [`N104.lean`](SquarePacking/Cases/N104.lean) | [`n-104.yaml`](witnesses/n-104.yaml) |
| 107 | `rational-tightened` | `10.846667192843491...` | `10.84666719284349` | `-1.085e-19` | Károly Hajba | [`N107.lean`](SquarePacking/Cases/N107.lean) | [`n-107.yaml`](witnesses/n-107.yaml) |
| 125 | `exact-sqrt2` | `11 + sqrt(2)/2` | `11.70710678118655` | `-1.171e-19` | Kingbird | [`N125.lean`](SquarePacking/Cases/N125.lean) | [`n-125.yaml`](witnesses/n-125.yaml) |
| 149 | `exact-sqrt2` | `12 + sqrt(2)/2` | `12.70710678118655` | `-1.271e-19` | Kingbird | [`N149.lean`](SquarePacking/Cases/N149.lean) | [`n-149.yaml`](witnesses/n-149.yaml) |
| 150 | `exact-sqrt2` | `5 + 11*sqrt(2)/2` | `12.77817459305203` | `-7.232e-15` | David Ellsworth | [`N150.lean`](SquarePacking/Cases/N150.lean) | [`n-150.yaml`](witnesses/n-150.yaml) |
| 151 | `rational-tightened` | `12.822875655532295...` | `12.82287565553230` | `-1.282e-19` | David Ellsworth / David W. Cantrell | [`N151.lean`](SquarePacking/Cases/N151.lean) | [`n-151.yaml`](witnesses/n-151.yaml) |
| 170 | `exact-sqrt2` | `10 + 5*sqrt(2)/2` | `13.53553390593274` | `-1.354e-19` | Károly Hajba | [`N170.lean`](SquarePacking/Cases/N170.lean) | [`n-170.yaml`](witnesses/n-170.yaml) |
| 171 | `exact-rational` | `13 + 4/7` | `13.57142857142858` | `-1.357e-19` | David Ellsworth | [`N171.lean`](SquarePacking/Cases/N171.lean) | [`n-171.yaml`](witnesses/n-171.yaml) |
| 174 | `exact-sqrt2` | `13 + sqrt(2)/2` | `13.70710678118655` | `-1.371e-19` | Kingbird | [`N174.lean`](SquarePacking/Cases/N174.lean) | [`n-174.yaml`](witnesses/n-174.yaml) |
| 198 | `exact-rational` | `14 + 4/7` | `14.57142857142858` | `-1.457e-19` | Kingbird | [`N198.lean`](SquarePacking/Cases/N198.lean) | [`n-198.yaml`](witnesses/n-198.yaml) |
| 201 | `exact-sqrt2` | `14 + sqrt(2)/2` | `14.70710678118655` | `-1.471e-19` | Kingbird | [`N201.lean`](SquarePacking/Cases/N201.lean) | [`n-201.yaml`](witnesses/n-201.yaml) |
| 203 | `exact-sqrt2` | `7 + 11*sqrt(2)/2` | `14.77817459305203` | `-1.478e-19` | David Ellsworth | [`N203.lean`](SquarePacking/Cases/N203.lean) | [`n-203.yaml`](witnesses/n-203.yaml) |
| 205 | `rational-tightened` | `14.824451146124089...` | `14.82445114612409` | `-1.482e-19` | David Ellsworth | [`N205.lean`](SquarePacking/Cases/N205.lean) | [`n-205.yaml`](witnesses/n-205.yaml) |
| 230 | `exact-rational` | `15 + 28/41` | `15.68292682926830` | `-1.568e-19` | David Ellsworth | [`N230.lean`](SquarePacking/Cases/N230.lean) | [`n-230.yaml`](witnesses/n-230.yaml) |
| 231 | `exact-sqrt2` | `15 + sqrt(2)/2` | `15.70710678118655` | `-1.571e-19` | Kingbird | [`N231.lean`](SquarePacking/Cases/N231.lean) | [`n-231.yaml`](witnesses/n-231.yaml) |
| 233 | `exact-sqrt2` | `8 + 11*sqrt(2)/2` | `15.77817459305203` | `-1.578e-19` | Kingbird | [`N233.lean`](SquarePacking/Cases/N233.lean) | [`n-233.yaml`](witnesses/n-233.yaml) |
| 235 | `rational-tightened` | `15.826605633428567...` | `15.82660563342857` | `-4.405e-37` | David Ellsworth, David W. Cantrell | [`N235.lean`](SquarePacking/Cases/N235.lean) | [`n-235.yaml`](witnesses/n-235.yaml) |
| 257 | `exact-sqrt2` | `13 + 5*sqrt(2)/2` | `16.53553390593274` | `-1.654e-19` | David Ellsworth | [`N257.lean`](SquarePacking/Cases/N257.lean) | [`n-257.yaml`](witnesses/n-257.yaml) |
| 265 | `exact-sqrt2` | `9 + 11*sqrt(2)/2` | `16.77817459305203` | `-1.678e-19` | Kingbird | [`N265.lean`](SquarePacking/Cases/N265.lean) | [`n-265.yaml`](witnesses/n-265.yaml) |
| 296 | `exact-sqrt2` | `17 + sqrt(2)/2` | `17.70710678118655` | `-1.771e-19` | Kingbird | [`N296.lean`](SquarePacking/Cases/N296.lean) | [`n-296.yaml`](witnesses/n-296.yaml) |

## Quick verification

Requires [`elan`](https://github.com/leanprover/elan) (Lean toolchain is pinned to `leanprover/lean4:v4.37.1` with Mathlib `58f6e1ab`).

```sh
lake exe cache get
lake build
lake env lean SquarePacking/Verify.lean
```

All 54 theorems (`feasible` and `beats_verified_upper` for each of the 27 counts) print only axioms from `{propext, Classical.choice, Quot.sound}`. Incremental build time on Apple Silicon after downloading the Mathlib cache was ~1 minute (the 14 rational cases build in < 10 s; the 13 `ℚ(√2)` cases build in ~47 s in parallel).

An independent stdlib-only Python verifier is also included for the companion `Witness/v2` coordinate files:

```sh
python3 scripts/verify_witnesses.py
```

## Repository layout and trust boundary

| Path | Purpose |
| --- | --- |
| [`SquarePacking/Geometry.lean`](SquarePacking/Geometry.lean) | Top-level mathematical statement `SquareFeasible n L`: `n` closed unit squares with arbitrary real translations and rotations in `[0, L] × [0, L]` and pairwise disjoint interiors (edge/corner contact allowed). |
| [`SquarePacking/Check.lean`](SquarePacking/Check.lean) | One-sided certified ordered-arithmetic interface and separating-line soundness. |
| [`SquarePacking/Pose.lean`](SquarePacking/Pose.lean) | Unit-square pose validation (unit edge length, containment) and separating-axis tests. |
| [`SquarePacking/BoxTree.lean`](SquarePacking/BoxTree.lean) | Bounding-volume hierarchy checker and `treeRational` soundness theorem. |
| [`SquarePacking/Sqrt2.lean`](SquarePacking/Sqrt2.lean) | Exact ordered arithmetic in `ℤ[√2]`, `treeSqrt2`, and `sqrt2_bound_lt`. |
| `SquarePacking/Cases/N*.lean` | One proof file per count with `feasible` and `beats_verified_upper`. |
| [`SquarePacking/Verify.lean`](SquarePacking/Verify.lean) | `#print axioms` audit for all 54 theorems. |
| `witnesses/n-*.yaml` | Companion `Witness/v2` center-basis files (`rational` and `algebraic-number-field`). |
| [`scripts/verify_witnesses.py`](scripts/verify_witnesses.py) | Independent stdlib-only Python verifier for all 27 YAML witnesses. |
| [`ATTRIBUTIONS.md`](ATTRIBUTIONS.md) | Full per-count author credits and source URLs. |

To audit the proofs, inspect the definition of `SquareFeasible` in `SquarePacking/Geometry.lean` and run `lake build && lake env lean SquarePacking/Verify.lean`. The bounding-volume hierarchy bounds and separating-axis hints in `SquarePacking/Cases/*.lean` are untrusted hints verified by `decide +kernel`.

## Attributions and license

- **Original Lean formalization and scripts**: [MIT License](LICENSE).
- **Companion witness coordinates**: Derived from published decimal drawings in **Joshua Levy, The Squares Project** ([`jlevy/squares`](https://github.com/jlevy/squares)) and the **Kingbird catalogue** ([`kingbird.myphotos.cc`](https://kingbird.myphotos.cc/packing/squares_in_squares.html)) under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). See [`ATTRIBUTIONS.md`](ATTRIBUTIONS.md) for full per-count discovery and improvement credits.
