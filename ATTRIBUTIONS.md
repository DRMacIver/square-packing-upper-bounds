# Attributions and Licensing

## Licensing

- **Lean 4 checker library, case proofs, and verification scripts** (`SquarePacking/`, `SquarePacking.lean`, `scripts/`): [MIT License](LICENSE), Copyright (c) 2026 David R. MacIver.
- **Coordinate witness files** (`witnesses/`): Derived from the known-best packing drawings published by **Joshua Levy, The Squares Project** ([`jlevy/squares`](https://github.com/jlevy/squares)) and the **Kingbird catalogue** ([`kingbird.myphotos.cc`](https://kingbird.myphotos.cc/packing/squares_in_squares.html)), licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

The exact algebraic (`ℤ[√2]` and exact rational) and tightened rational witnesses in this repository were reconstructed from the published decimal drawings at `jlevy/squares@ac303ae4aff3e0636fd167351096d3ccdecbae0a` and independently verified in Lean 4 and Python. Original packing discovery and improvement credit belongs to the authors listed below.

## Per-count credits

| `n` | Kind | Proved side | Found by | Improved by | Upstream source |
| ---: | --- | --- | --- | --- | --- |
| 28 | `rational-tightened` | `5.824444616674059...` | David Ellsworth | — | [SVG](https://kingbird.myphotos.cc/packing/square-28.svg) · `packing/witnesses/known-best/n-028.yaml` |
| 39 | `rational-tightened` | `6.810722083068649...` | Thomas Schadt | — | [SVG](https://kingbird.myphotos.cc/packing/square-39.svg) · `packing/witnesses/known-best/n-039.yaml` |
| 41 | `rational-tightened` | `6.926693094468802...` | Thomas Schadt | — | [SVG](https://kingbird.myphotos.cc/packing/square-41.svg) · `packing/witnesses/known-best/n-041.yaml` |
| 50 | `exact-rational` | `7 + 4/7` | Thomas Schadt | — | [SVG](https://kingbird.myphotos.cc/packing/square-50.svg) · `packing/witnesses/known-best/n-050.yaml` |
| 53 | `rational-tightened` | `7.822875655532295...` | David W. Cantrell | David W. Cantrell, David Ellsworth | [SVG](https://kingbird.myphotos.cc/packing/square-53.svg) · `packing/witnesses/known-best/n-053.yaml` |
| 55 | `rational-tightened` | `7.945771007503913...` | Thomas Schadt | David Ellsworth | [SVG](https://kingbird.myphotos.cc/packing/square-55.svg) · `packing/witnesses/known-best/n-055.yaml` |
| 71 | `rational-tightened` | `8.944071557570316...` | Thomas Schadt | — | [SVG](https://kingbird.myphotos.cc/packing/square-71.svg) · `packing/witnesses/known-best/n-071.yaml` |
| 104 | `exact-sqrt2` | `10 + sqrt(2)/2` | Unlisted in upstream register | — | [SVG](https://kingbird.myphotos.cc/packing/square-104.svg) · `packing/witnesses/known-best/n-104.yaml` |
| 107 | `rational-tightened` | `10.846667192843491...` | Károly Hajba | — | [SVG](https://kingbird.myphotos.cc/packing/square-107.svg) · `packing/witnesses/known-best/n-107.yaml` |
| 125 | `exact-sqrt2` | `11 + sqrt(2)/2` | Unlisted in upstream register | — | [SVG](https://kingbird.myphotos.cc/packing/square-125.svg) · `packing/witnesses/known-best/n-125.yaml` |
| 149 | `exact-sqrt2` | `12 + sqrt(2)/2` | Unlisted in upstream register | — | [SVG](https://kingbird.myphotos.cc/packing/square-149.svg) · `packing/witnesses/known-best/n-149.yaml` |
| 150 | `exact-sqrt2` | `5 + 11*sqrt(2)/2` | David Ellsworth | — | [SVG](https://kingbird.myphotos.cc/packing/square-150.svg) · `packing/witnesses/known-best/n-150.yaml` |
| 151 | `rational-tightened` | `12.822875655532295...` | David Ellsworth | David W. Cantrell | [SVG](https://kingbird.myphotos.cc/packing/square-151.svg) · `packing/witnesses/known-best/n-151.yaml` |
| 170 | `exact-sqrt2` | `10 + 5*sqrt(2)/2` | Károly Hajba | — | [SVG](https://kingbird.myphotos.cc/packing/square-170b.svg) · `packing/witnesses/known-best/n-170.yaml` |
| 171 | `exact-rational` | `13 + 4/7` | David Ellsworth | — | [SVG](https://kingbird.myphotos.cc/packing/square-171.svg) · `packing/witnesses/known-best/n-171.yaml` |
| 174 | `exact-sqrt2` | `13 + sqrt(2)/2` | Unlisted in upstream register | — | [SVG](https://kingbird.myphotos.cc/packing/square-174.svg) · `packing/witnesses/known-best/n-174.yaml` |
| 198 | `exact-rational` | `14 + 4/7` | Unlisted in upstream register | — | [SVG](https://kingbird.myphotos.cc/packing/square-198.svg) · `packing/witnesses/known-best/n-198.yaml` |
| 201 | `exact-sqrt2` | `14 + sqrt(2)/2` | Unlisted in upstream register | — | [SVG](https://kingbird.myphotos.cc/packing/square-201.svg) · `packing/witnesses/known-best/n-201.yaml` |
| 203 | `exact-sqrt2` | `7 + 11*sqrt(2)/2` | David Ellsworth | — | [SVG](https://kingbird.myphotos.cc/packing/square-203a.svg) · `packing/witnesses/known-best/n-203.yaml` |
| 205 | `rational-tightened` | `14.824451146124089...` | David Ellsworth | David Ellsworth | [SVG](https://kingbird.myphotos.cc/packing/square-205.svg) · `packing/witnesses/known-best/n-205.yaml` |
| 230 | `exact-rational` | `15 + 28/41` | David Ellsworth | — | [SVG](https://kingbird.myphotos.cc/packing/square-230.svg) · `packing/witnesses/known-best/n-230.yaml` |
| 231 | `exact-sqrt2` | `15 + sqrt(2)/2` | Unlisted in upstream register | — | [SVG](https://kingbird.myphotos.cc/packing/square-231.svg) · `packing/witnesses/known-best/n-231.yaml` |
| 233 | `exact-sqrt2` | `8 + 11*sqrt(2)/2` | Unlisted in upstream register | — | [SVG](https://kingbird.myphotos.cc/packing/square-233.svg) · `packing/witnesses/known-best/n-233.yaml` |
| 235 | `rational-tightened` | `15.826605633428567...` | David Ellsworth, David W. Cantrell | — | [SVG](https://kingbird.myphotos.cc/packing/square-235.svg) · `packing/witnesses/known-best/n-235.yaml` |
| 257 | `exact-sqrt2` | `13 + 5*sqrt(2)/2` | David Ellsworth | — | [SVG](https://kingbird.myphotos.cc/packing/square-257a.svg) · `packing/witnesses/known-best/n-257.yaml` |
| 265 | `exact-sqrt2` | `9 + 11*sqrt(2)/2` | Unlisted in upstream register | — | [SVG](https://kingbird.myphotos.cc/packing/square-265.svg) · `packing/witnesses/known-best/n-265.yaml` |
| 296 | `exact-sqrt2` | `17 + sqrt(2)/2` | Unlisted in upstream register | — | [SVG](https://kingbird.myphotos.cc/packing/square-296.svg) · `packing/witnesses/known-best/n-296.yaml` |

## Notes on unlisted authors

For counts where `found_by` is unlisted in the `jlevy/squares` register (`104, 125, 149, 174, 198, 201, 231, 233, 265, 296`), the packings originate from the Kingbird catalogue (`kingbird.myphotos.cc`). In particular, `104, 125, 149, 174, 201, 231, 296` follow Göbel's diagonal-strip construction (`k + √2/2`), and `233, 265` follow the `k + 11√2/2` pattern associated with `n = 150` and `n = 203`.

## Reference snapshot

Previous verified upper bounds cited in `SquarePacking/Cases/*.lean` and `README.md` are taken from `jlevy/squares` commit [`ac303ae4aff3e0636fd167351096d3ccdecbae0a`](https://github.com/jlevy/squares/tree/ac303ae4aff3e0636fd167351096d3ccdecbae0a).
