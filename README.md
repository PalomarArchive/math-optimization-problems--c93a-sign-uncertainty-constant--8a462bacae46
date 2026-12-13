# One-Dimensional Positive Sign Uncertainty Constant Upper Bound (`C_93a`)

This self-contained static verification package provides the exact dyadic even-Laguerre perturbation certificate, the SHA-256 pinned upstream `[BCK2026]` base witness (`Apache-2.0`), and a unified verifier (`verify_c93a.py`, supporting both Python 3 standard-library-only exact checking and full-domain `python-flint`/Arb verification) establishing the computer-assisted upper bound

$$
C_{93a} = A_+(1)^2 \le \frac{60695981701005691}{200000000000000000} = 0.303479908505028455^*
$$

for the one-dimensional positive sign uncertainty constant (`teorth/optimizationproblems`, `constants/93a.md`; Problem 6.11 of `[GGSTW2025]`, `arXiv:2511.02864`), lowering the upper bound of `[LaV2026]` (`0.303487806321338135*`) by `7.8978163e-6` and of `[BCK2026]` (`0.303490059061597222*`, `doi:10.5281/zenodo.24581721`) by `1.0150557e-5`.

> **Verification status & upstream dependency**: Computer-assisted exact-rational + Arb ball-arithmetic certificate (`*` not formally checked in a proof assistant). Positivity of the base polynomial $P(t) \ge 0$ on $[960, \infty)$ is relied upon conditionally on the upstream Lean 4 tail proof inside `NextProof.projected_rational_upper` of `[BCK2026]` (`v1.0.0`, `doi:10.5281/zenodo.24581721`, `https://github.com/Hallllllll/bck-sign-uncertainty-1d-lean4/tree/v1.0.0`) for the unmodified SHA-256 pinned file `upper-bound-exact/BCK-degree-16384.json` (`ae71adf610b66f2742021b8abcb7fb0156d79936db44b727eee18fe4891213a8`, metadata `"t": "1906888/1000000"`, Lean cutoff $t_c = 1906884279970892581/10^{18} < 960$, Apache-2.0; see `NOTICE`), rather than re-proved inside this repository. The verifier enforces every check via explicit `ValueError` exceptions (zero `assert` statements, safe under `python3 -B -I -O`).

## Files

- `upper-bound-exact/cert_c93a_k150_t0_960.json` — Exact dyadic-rational correction certificate (`6,163` B, `K = 150` even-Laguerre modes, `T_0 = 960`, `t_1 = 1906820502143/10^{12}`, `U = 60695981701005691/200000000000000000`, SHA-256 `5506207b3f5866a5e56e341c42937632ea6ddc62cf0f6a998c6ac01f73bdf904`).
- `upper-bound-exact/BCK-degree-16384.json` — Unmodified upstream `[BCK2026]` v1.0.0 degree-$16{,}384$ witness (`332,889` B, SHA-256 `ae71adf610b66f2742021b8abcb7fb0156d79936db44b727eee18fe4891213a8`, Apache-2.0).
- `upper-bound-exact/verify_c93a.py` — Unified verifier (zero `assert`, strict JSON parser rejecting duplicate keys/floats/`NaN`, runtime Machin $\pi_{\mathrm{lo}} < \pi$ proof, exact $Q(0) = F(0) < 0$ and $Q(t_1) > 0$ giving $F(r_1) = e^{-t_1/2} Q(t_1) > 0$ at $r_1 = \sqrt{t_1/(2\pi)}$, pure-integer Descartes shift + Vincent–Collins–Akritas proof of $D(t) > 0$ on $[960, \infty)$, FLINT complex root isolation on $D(t)$, full-domain Arb polynomial Taylor-shift enclosures proving $Q(t) > 0$ on all of $[t_1, 960]$, outward decimal display, and `11/11` adversarial negative controls including an interior planted dip inside $[3, 40]$). Supports `--stdlib-only` (Python 3 standard library only) and default full-domain mode (`python-flint`).
- `PROOF.md` — Self-contained mathematical proof, exact Arb enclosure derivation, verification boundary, and bibliography.
- `NOTICE` & `THIRD_PARTY_LICENSES/APACHE-2.0-BCK2026.txt` — Upstream license and attribution notices for `[BCK2026]` (Apache-2.0) and `[LaV2026]`.
- `SHA256SUMS.txt` — SHA-256 manifest for all tracked files.

## Verification Commands

```bash
sha256sum -c SHA256SUMS.txt

# 1. Exact algebraic, endpoint, and tail verification (Python 3 standard library only):
python3 -B -I -O upper-bound-exact/verify_c93a.py --stdlib-only

# 2. Full-domain verification (exact stdlib checks + FLINT root isolation + Arb compact-zone [t1, 960]
#    Taylor-shift enclosure + all adversarial negative controls; requires `python-flint`):
python3 -B -O upper-bound-exact/verify_c93a.py --workers 2
```

### Recorded Validation Summary

- `python3 -B -I -O upper-bound-exact/verify_c93a.py --stdlib-only` (Python 3 standard library only): **PASS** (`80.85 s`; `--tail-only` `71.79 s`)
  - Exact Machin $\pi$ check: $\pi_{\mathrm{lo}} = 6283185307179586476925286766559 / (2 \times 10^{30}) < \pi$, certifying $t_1/(2\pi_{\mathrm{lo}}) \in [0.303479908505028453144,\, 0.303479908505028453145] \le U = 60695981701005691/200000000000000000$.
  - Exact integer tail $D(t) > 0$ on $[960, \infty)$: $\deg D = 298$, Descartes shift $B = 1200$, `14` VCA bisection cells (`65.18 s`).
  - Exact endpoint evaluations: $Q(0) = F(0) \in [-2.0000000 \times 10^{-8},\, -1.9999999 \times 10^{-8}] < 0$, $Q(t_1) \in [1.0502447 \times 10^{-7},\, 1.0502448 \times 10^{-7}] > 0$ (hence $F(r_1) = e^{-t_1/2} Q(t_1) > 0$ at $r_1 = \sqrt{t_1 / (2\pi)}$) (`2.04 s`).
  - Adversarial negative controls: all `9/9` stdlib sub-controls (`NC1a`–`NC1c`, `NC2`–`NC5`, `NC6a`–`NC6b`) rejected.
- `python3 -B -O upper-bound-exact/verify_c93a.py --workers 2` (full-domain exact + `python-flint`/Arb): **PASS** (`223.50 s` total including all `11/11` negative controls)
  - FLINT exact integer root isolation on $D(t)$: `298/298` complex roots isolated, `0` real roots $\ge 960$.
  - Full compact-zone Arb Taylor-shift enclosure of $Q(t) > 0$ on $[t_1, 960]$ (hence $F(x) = e^{-\pi x^2} Q(2\pi x^2) > 0$ for all $x$ with $2\pi x^2 \in [t_1, 960]$): `47` macro-intervals, `3,226` sub-interval checks, peak working precision `11,603` bits, minimum certified scaled lower bound `3.990e-08` (`29.52 s`).
  - Adversarial negative controls: all `11/11` rejected, including `NC7` (FLINT root isolation at $T_0 = 3$) and `NC8` (interior planted dip at $t^* = 7/2$ inside $[3, 7]$ with strictly positive endpoints).

## AI Assistance

Prepared with AI assistance.

---

## License

Original files in this package are licensed under [CC-BY-NC-SA-4.0](LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International). The redistributed unmodified upstream witness `upper-bound-exact/BCK-degree-16384.json` remains licensed under the [Apache License, Version 2.0](THIRD_PARTY_LICENSES/APACHE-2.0-BCK2026.txt) (see [NOTICE](NOTICE)).
