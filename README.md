# Positive Sign Uncertainty Constant Upper Bound in Dimension 1 (`C_93a`)

## Lean Formalization: `upper-bound-lean/`

The Lean development in [`upper-bound-lean/`](upper-bound-lean/) proves

$$
C_{93a} = A_+(1)^2 \le \frac{758066089}{2500000000} = 0.3032264356
$$

for the one-dimensional squared positive sign uncertainty constant (`teorth/optimizationproblems`, `constants/93a.md`). Unlike the archived static certificate in `upper-bound-exact/`, which relies conditionally on the upstream tail-positivity proof of `Hallllllll/bck-sign-uncertainty-1d-lean4`, `upper-bound-lean/` certifies both compact-domain positivity and tail dominance inside Lean using a separate Gaussian witness.

The certificate contains 5,453 Gaussian-pair entries (5,405 with nonzero coefficients; 16 zero slots in `SG10` and 32 in `SG11`) with exact 48-bit dyadic rational coefficients at `r = 27533/50000 = 0.55066`, occupying 12 uniform grids (`a in {1/4, 1/2, 1, ..., 512}`) plus one additional tail pair (`a = 1/1024, s = 220`). Positivity on `[r, 224]` is verified across 16,103 cells (7,909 in zone A, 3,072 in zone B, 5,121 in zone C, and 1 entry cell; see `upper-bound-lean/SignUnc/SwarUpper*.lean`) using Bluestein chirp reduction with packed-integer convolution and 3-zone degree-14 Taylor bisection, while `[224, inf)` is handled analytically.

### Prior Upper Bounds

| Upper Bound (`C_93a = A_+(1)^2`) | Reference | Status | Margin above `0.3032264356` |
| :--- | :--- | :--- | :--- |
| `<= (5509/10000)^2 = 0.30349081` | Tomar (`sign-uncertainty-constant` v6) | Lean-verified | `2.643744e-4` |
| `<= 0.303490059...` | `Hallllllll/bck-sign-uncertainty-1d-lean4` v1.0.0 (`[BCK2026]` in archived `PROOF.md`) | Lean-verified | `2.63623e-4` |
| `<= 60697561264267627 / 200000000000000000 = 0.303487806321338135*` | `[LaV2026]` | Starred (`*`) | `2.613707e-4` |
| `<= 60695981701005691 / 200000000000000000 = 0.303479908505028455*` | Archived commit `167ebe10e4` (`upper-bound-exact/`) | Starred (`*`) | `2.534729e-4` |
| `<= 758066089 / 2500000000 = 0.3032264356` | This work (`upper-bound-lean/`) | Unreviewed Lean 4.36.0 formalization | — |

Entries marked `*` indicate minimal verification status in `teorth/optimizationproblems` (external script verification rather than a full proof-assistant formalization). Both Tomar (`sign-uncertainty-constant` v6) and `Hallllllll/bck-sign-uncertainty-1d-lean4` (`v1.0.0`) are Lean 4 formalizations; the archived `PROOF.md` (lines 19–20) had informally kept `*` annotations from an earlier `teorth` catalog snapshot.

### Building `upper-bound-lean/`

```bash
cd upper-bound-lean
sha256sum -c SHA256SUMS.txt
lake exe cache get
lake build Challenge Solution
```

See [`upper-bound-lean/README.md`](upper-bound-lean/README.md) for the module overview and verification boundary, and [`NOTICE`](NOTICE) / [`THIRD_PARTY_NOTICES.md`](THIRD_PARTY_NOTICES.md) for upstream Apache-2.0 attributions.

## Archived Static Certificate: `upper-bound-exact/`

The earlier certificate at commit `167ebe10e4a89218fc0c6c87be806237e8753d5b` (`C_93a <= 60695981701005691 / 200000000000000000 = 0.303479908505028455*`) is archived unmodified in `upper-bound-exact/` and [`PROOF.md`](PROOF.md). The archived certificate relies on the tail-positivity proof of `Hallllllll/bck-sign-uncertainty-1d-lean4`; the new Lean proof in `upper-bound-lean/` uses a separate Gaussian witness.

### Errata for Archived `upper-bound-exact/` (`167ebe10e4`)

The archived files are kept unchanged to preserve commit `167ebe10e4`; readers inspecting them should note three documentation discrepancies in the archived material:
- `PROOF.md` (line 19) writes `"squared radius 5509/10000"`, whereas `5509/10000` is the unsquared radius `r` (the squared radius is `(5509/10000)^2 = 30349081/100000000 = 0.30349081`).
- `PROOF.md` (line 87) writes the working precision formula with a ceiling (`11,604` bits), whereas `upper-bound-exact/verify_c93a.py` uses `int(...) + 160` (`11,603` bits). The Arb ball-arithmetic enclosure still certifies positivity at 11,603 bits.
- Comments in `upper-bound-exact/verify_c93a.py` and `PROOF.md` occasionally write `F(t)` where the evaluated quantity is the polynomial `Q(t)` in `F(x) = Q(2 pi x^2) exp(-pi x^2)` (with physical endpoint `r_1 = sqrt(t_1 / (2 pi))`). At `t_1`, `verify_c93a.py` computes an exact integer numerator over an explicit positive denominator `(2q)^N N!` (`Fraction`), and center Taylor coefficients are enclosed with Arb rather than computed in exact rational arithmetic.

## Integrity

`SHA256SUMS.txt` at the repository root covers all tracked files across the repository outside itself. `upper-bound-lean/SHA256SUMS.txt` covers all tracked files inside `upper-bound-lean/` outside itself.

## AI Assistance

Prepared with AI assistance.

## License

Apache License, Version 2.0 (see [`LICENSE`](LICENSE), [`NOTICE`](NOTICE), and [`THIRD_PARTY_NOTICES.md`](THIRD_PARTY_NOTICES.md)). Commit `167ebe10e4a89218fc0c6c87be806237e8753d5b` (`upper-bound-exact/`) was originally released by G. Du under CC-BY-NC-SA-4.0 and remains intact in git history; from this release forward, the repository is licensed under the Apache License, Version 2.0.
