# Certified Upper Bound for the One-Dimensional Positive Sign Uncertainty Constant ($C_{93a} \le 60695981701005691/200000000000000000 = 0.303479908505028455^*$)

## 1. Statement of Result

Using the unitary Fourier transform $\widehat{f}(\xi) := \int_{\mathbb{R}} f(x) e^{-2\pi i x \xi}\,dx$, consider nonzero, real-valued, even, continuous functions $f \in L^1(\mathbb{R})$ with $\widehat{f} \in L^1(\mathbb{R})$, $f(0), \widehat{f}(0) \le 0$, such that both $f$ and $\widehat{f}$ are eventually nonnegative (for any function $g$, let $A(g) := \inf\{r > 0 : g(x) \ge 0 \text{ for all } |x| \ge r\}$ with the convention $\inf \emptyset := +\infty$). The squared one-dimensional positive sign uncertainty constant (`[GGSTW2025]` Problem 6.11; `[Tom2026]` Lemma 2.4 showing equivalence between strict and weak inequalities at the origin) is

$$
C_{93a} = A_+(1)^2 := \inf_f A(f) A(\widehat{f}).
$$

Perturbing the SHA-256 pinned degree-$16{,}384$ even-Laguerre witness $P$ of `[BCK2026]` by a $150$-mode exact dyadic-rational even-Laguerre polynomial $D$ (degree $298$), we obtain the computer-assisted upper bound

$$
C_{93a} = A_+(1)^2 \le \frac{60695981701005691}{200000000000000000} = 0.303479908505028455^*.
$$

### Comparison with Prior Upper Bounds and Verification Scope

- `[Tom2026]` proved $C_{93a} \le 0.30349081^*$ (squared radius $5509/10000$ via self-Fourier Gaussian mixtures, with Lean proofs).
- `[BCK2026]` proved $C_{93a} \le 151745029530798611/500000000000000000 = 0.303490059061597222^*$ in Lean 4 (`NextProof.projected_rational_upper`, tag `v1.0.0`, `doi:10.5281/zenodo.24581721`) using an $8{,}193$-mode degree-$16{,}384$ even-Laguerre polynomial $P(t)$ (`BCK-degree-16384.json`, whose metadata records rational parameter `"t": "1906888/1000000"`, while the upstream Lean proof establishes nonnegativity of $P(t)$ from its tighter cutoff $t_c = 1906884279970892581/10^{18}$ onward).
- `[LaV2026]` introduced the dyadic even-Laguerre perturbation method on top of `[BCK2026]`, adding $56$ dyadic modes ($T_0 = 440$) to achieve $60697561264267627/200000000000000000 = 0.303487806321338135^*$ (lower than `[BCK2026]` by $2.2527402591 \times 10^{-6}$).

Our $150$-mode perturbation (`T_0 = 960`, `t_1 = 1906820502143/10^{12}`) lowers the upper bound of `[LaV2026]` by $7.8978163097 \times 10^{-6}$ and of `[BCK2026]` by $1.0150556566 \times 10^{-5}$. This deliverable is a computer-assisted certificate (`*`, not formally checked in a proof assistant); positivity of the base polynomial $P(t)$ on $[960, \infty)$ is relied upon conditionally on the internal tail-positivity proof for the SHA-256 pinned witness `BCK-degree-16384.json` (`ae71adf610b66f2742021b8abcb7fb0156d79936db44b727eee18fe4891213a8`) inside `[BCK2026]` (`v1.0.0`, `NextProof.projected_rational_upper`), rather than re-proved inside this repository.

---

## 2. Self-Fourier Witness Construction

Set $t := 2\pi x^2$ and define

$$
F(x) := \bigl(P(t) + D(t)\bigr) e^{-\pi x^2}, \qquad
P(t) := \sum_{k=0}^{8192} c_k L_{2k}^{(-1/2)}(t), \qquad
D(t) := \sum_{k=0}^{149} g_k L_{2k}^{(-1/2)}(t),
$$

where:
- $\{c_k\}_{k=0}^{8192}$ are the $8{,}193$ exact rational coefficients of `[BCK2026]` (`BCK-degree-16384.json`, schema `even-laguerre-alpha-minus-half-v1`), and
- $\{g_k\}_{k=0}^{149}$ are the $150$ exact dyadic-rational coefficients (every denominator a power of $2$) stored in `cert_c93a_k150_t0_960.json` (SHA-256 `5506207b3f5866a5e56e341c42937632ea6ddc62cf0f6a998c6ac01f73bdf904`).

### Proposition 2.1 (Self-Fourier Symmetry and Regularity)
The function $F$ is real-valued, even, Schwartz-class (hence continuous with $F, \widehat{F} \in L^1(\mathbb{R})$), and satisfies $\widehat{F}(\xi) = F(\xi)$ for all $\xi \in \mathbb{R}$.

*Proof.* Generalized Laguerre polynomials of parameter $\alpha = -1/2$ satisfy the standard Hermite identity (DLMF 18.7.E19)
$$
L_{2k}^{(-1/2)}(2\pi x^2) = \frac{1}{2^{4k}\,(2k)!} H_{4k}\!\left(\sqrt{2\pi}\, x\right) \qquad (k \ge 0),
$$
where $H_m(y) = (-1)^m e^{y^2} \frac{d^m}{dy^m} e^{-y^2}$ is the physicist's Hermite polynomial. Under the unitary Fourier transform $\widehat{f}(\xi) = \int_{\mathbb{R}} f(x) e^{-2\pi i x \xi}\,dx$, each Hermite–Gaussian $H_m(\sqrt{2\pi}\, x) e^{-\pi x^2}$ is an eigenfunction with eigenvalue $(-i)^m$. Since $m = 4k$ is a multiple of $4$, $(-i)^{4k} = 1$, so every basis term $L_{2k}^{(-1/2)}(2\pi x^2) e^{-\pi x^2}$ is a $+1$ eigenfunction of the Fourier transform. Being a finite real linear combination of even Hermite–Gaussians, $F$ is real-valued, even, Schwartz-class, and satisfies $\widehat{F} = F$. $\square$

---

## 3. Verification of the Four Sign Conditions

Write $W_{2k} := c_k + g_k$ ($0 \le k \le 149$), $W_{2k} := c_k$ ($150 \le k \le 8192$), and $W_{2k+1} := 0$, so $Q(t) := P(t) + D(t) = \sum_{n=0}^{16384} W_n L_n^{(-1/2)}(t)$. Because $e^{-\pi x^2} > 0$, the sign of $F(x)$ coincides identically with the sign of $Q(2\pi x^2)$.

### 3.1 Exact Negativity at the Origin: $F(0) < 0$

At $t = 0$, $L_{2k}^{(-1/2)}(0) = \binom{2k - 1/2}{2k} = \prod_{j=1}^{k} \frac{(4j - 3)(4j - 1)}{(4j)(4j - 2)}$ is an exact dyadic rational. The verifier `verify_c93a.py` evaluates $F(0) = Q(0) = \sum_{k=0}^{8192} W_{2k} L_{2k}^{(-1/2)}(0)$ in exact rational arithmetic (zero rounding), certifying $F(0) \approx -2.0 \times 10^{-8} < 0$.

### 3.2 Exact Endpoint Positivity at $t_1$: $Q(t_1) > 0$ (hence $F(r_1) > 0$)

Let $t_1 := 1906820502143 / 10^{12} = p / q$ and $r_1 := \sqrt{t_1 / (2\pi)}$. Using the three-term Laguerre recurrence
$$
(n + 1) L_{n+1}^{(-1/2)}(t) = \left(2n + \frac{1}{2} - t\right) L_n^{(-1/2)}(t) - \left(n - \frac{1}{2}\right) L_{n-1}^{(-1/2)}(t)
$$
with rescaled integers $S_n := (2q)^n n!\, L_n^{(-1/2)}(p/q) \in \mathbb{Z}$, we obtain the exact denominator-free integer recurrence
$$
S_0 = 1, \qquad S_1 = q - 2p, \qquad S_{n+1} = \bigl(q(4n + 1) - 2p\bigr) S_n - q^2 n (4n - 2) S_{n-1}.
$$
Clearing the common denominator of $\{W_n\}$ yields an exact integer value for the polynomial $Q(t_1)$, certified strictly positive ($Q(t_1) \in [1.0502447 \times 10^{-7},\, 1.0502448 \times 10^{-7}] > 0$) by `verify_c93a.py`; hence at the physical cutoff $r_1 = \sqrt{t_1 / (2\pi)}$, $F(r_1) = e^{-t_1/2} Q(t_1) > 0$.

### 3.3 Asymptotic Tail Positivity on $[T_0, \infty)$ with $T_0 = 960$

We decompose $Q(t) = P(t) + D(t)$ for $t \ge T_0 = 960$:

1. **Base witness tail $P(t) \ge 0$ (upstream `[BCK2026]` Lean 4 dependency)**: Both the JSON metadata cutoff $1906888/10^6 = 1.906888$ in `BCK-degree-16384.json` and the upstream Lean cutoff $t_c = 1906884279970892581 / 10^{18} \approx 1.906884$ lie strictly below $T_0 = 960$. Inside `[BCK2026]` (`v1.0.0`, `doi:10.5281/zenodo.24581721`, `https://github.com/Hallllllll/bck-sign-uncertainty-1d-lean4/tree/v1.0.0`), the Lean 4 proof of `NextProof.projected_rational_upper` establishes $P(t) \ge 0$ for all $t \ge t_c$ (hence for all $t \ge 960$) for the exact coefficient table distributed as `BCK-degree-16384.json`. The present verifier pins that file by its SHA-256 digest and cites this upstream tail positivity conditionally (without independently re-certifying $P(t) \ge 0$ on $[960, \infty)$).
2. **Correction tail $D(t) > 0$ on $[960, \infty)$ (two separately written exact proofs)**: Converting $D(t) = \sum_{k=0}^{149} g_k L_{2k}^{(-1/2)}(t)$ to monomial basis in exact rational arithmetic and clearing denominators yields a primitive degree-$298$ integer polynomial $Z \in \mathbb{Z}[t]$ with strictly positive leading coefficient:
   - **Pure-stdlib Descartes + VCA proof (`verify_c93a.py --stdlib-only` / Phase 1)**: Exact Horner synthetic shift $Z(1200 + y) \in \mathbb{Z}[y]$ has strictly positive constant term and all $299$ coefficients nonnegative, proving $Z(t) > 0$ on $[1200, \infty)$. On $[960, 1200]$, exact pure-integer Vincent–Collins–Akritas bisection maps each rational sub-interval $[a, b]$ via $t = (au + b)/(u + 1)$ ($u \in (0, \infty)$) to $P_4(u) = (u+1)^d q^d Z((au+b)/(u+1)) \in \mathbb{Z}[u]$; certifying $P_4(0) > 0$, $\mathrm{lc}(P_4) > 0$, and all coefficients of $P_4$ nonnegative on every cell proves $Z(t) > 0$ on $[960, 1200]$ (14 cells, zero floating-point operations).
   - **FLINT complex root isolation (`verify_c93a.py` default / Phase 2)**: `flint.fmpz_poly.complex_roots()` isolates all $298$ complex roots of $Z$ into disjoint complex balls, confirming zero real roots in $[960, \infty)$ together with $Z(960) > 0$ and $\mathrm{lc}(Z) > 0$.

Combining (1) and (2) gives $Q(t) = P(t) + D(t) > 0$ for all $t \ge 960$.

### 3.4 Compact-Zone Positivity on $[t_1, 960]$

Because $D(t)$ is permitted to take negative values on parts of $[t_c, 960]$ (offsetting the positive slack of $P(t)$), positivity of $Q(t) = P(t) + D(t) > 0$ across the entire compact interval $[t_1, 960]$ is certified directly by `verify_c93a.py` (default full-domain mode) using rigorous Arb ball arithmetic (`python-flint`):

1. **Monomial conversion**: Using $L_n^{(-1/2)}(t) = \sum_{j=0}^n \frac{(-1)^j \Gamma(n+1/2)}{j!\,(n-j)!\,\Gamma(j+1/2)} t^j$, the monomial coefficients $m_j = \frac{(-1)^j}{j!\,G_j} \sum_{n=j}^{16384} \frac{W_n G_n}{(n-j)!}$ ($G_n := \Gamma(n+1/2)/\Gamma(1/2)$) are enclosed by a single blocked Arb convolution at working precision $\ge \lceil 2\log_2(e)\sqrt{16384 \cdot 960}\rceil + 160 \approx 11{,}600$ bits.
2. **Contiguous partition & exact polynomial Taylor shift**: Partition $[t_1, 960]$ into contiguous exact rational intervals $[a_m, b_m]$ with midpoint $c_m = (a_m + b_m)/2$ and half-width $h_m = (b_m - a_m)/2$. On each $[a_m, b_m]$:
   - Drop tail monomials $n > K$ only while accumulating the explicit rigorous upper bound $R_K := \sum_{n=K+1}^{16384} |m_n| b_m^n$ (valid for all $t \in [0, b_m]$ since $b_m > 0$);
   - Compute exact center Taylor coefficients $q_j = \sum_{n=j}^K m_n \binom{n}{j} c_m^{n-j}$ ($0 \le j \le K$) via one blocked Arb convolution;
   - Truncate at degree $J$ ($J = 320$ for $b_m \le 310$, $J = 440$ for $b_m > 310$) with explicit rigorous remainder $R_{\mathrm{shift}} := R_K + \sum_{j=J+1}^{K} |q_j| h_m^j$, so $|Q(c_m + \delta) - \sum_{j=0}^J q_j \delta^j| \le R_{\mathrm{shift}}$ for all $|\delta| \le h_m$.
3. **Sub-cell re-expansion and adaptive dyadic bisection**: Partition $[-h_m, h_m]$ into $48$ uniform sub-cells $[x_i, x_i + w]$, re-expand at $x_i$ into $e_0, \dots, e_J$, truncate at $J_2 = 40$ with explicit tail $t_2 := \sum_{j=41}^J |e_j| w^j$ and total error $E := R_{\mathrm{shift}} + t_2$. On each dyadic sub-interval $[x_i + u_0, x_i + u_0 + r] \subseteq [x_i, x_i + w]$, re-expanding to $f_0, \dots, f_{J_2}$ yields, for every $u \in [0, r]$,
   $$
   Q(c_m + x_i + u_0 + u) \ge f_0 - E + u\!\left(f_1 - \sum_{k=2}^{J_2} |f_k| r^{k-1}\right) \ge f_0 - E + r \min\!\left(0,\; f_1 - \sum_{k=2}^{J_2} |f_k| r^{k-1}\right).
   $$
   Certifying strict positivity of this Arb ball lower bound on every leaf covering every $[a_m, b_m]$ proves $Q(t) > 0$ for all $t \in [t_1, 960]$.

---

## 4. Rational Reduction to $C_{93a} \le 0.303479908505028455$

From §2 and §3, $F = \widehat{F}$ satisfies $F(0) < 0$ and $F(x) > 0$ for all $|x| \ge r_1 := \sqrt{t_1 / (2\pi)}$. Therefore $A(F) = A(\widehat{F}) \le r_1$ and $C_{93a} = A_+(1)^2 \le r_1^2 = t_1 / (2\pi)$. The verifier proves at runtime via $30$-term exact alternating Taylor bounds on Machin's identity $\pi = 16\arctan(1/5) - 4\arctan(1/239)$ that

$$
\pi_{\mathrm{lo}} := \frac{314159265358979323846264338327950}{10^{32}} < \pi,
$$

and verify in exact `Fraction` arithmetic that

$$
C_{93a} \le \frac{t_1}{2\pi} < \frac{t_1}{2\pi_{\mathrm{lo}}} = \frac{1906820502143}{2 \cdot 10^{12} \cdot \pi_{\mathrm{lo}}} \le \frac{60695981701005691}{200000000000000000} = 0.303479908505028455.
$$

---

## 5. Verification Boundary

- **`upper-bound-exact/verify_c93a.py --stdlib-only`** (Python 3 standard library only, no floating-point arithmetic, zero `assert`) certifies SHA-256 pinning, schema and dyadic structure, Machin $\pi_{\mathrm{lo}} < \pi$, $U \ge t_1/(2\pi_{\mathrm{lo}})$, exact $Q(0) = F(0) < 0$, exact $Q(t_1) > 0$ (so $F(r_1) = e^{-t_1/2} Q(t_1) > 0$ at $r_1 = \sqrt{t_1/(2\pi)}$), exact pure-integer $D(t) > 0$ on $[960, \infty)$ via Descartes shift + VCA bisection, and stdlib adversarial negative controls. In `--stdlib-only` mode, interior positivity of $Q(t)$ on $(t_1, 960)$ is not checked.
- **`upper-bound-exact/verify_c93a.py`** (default full-domain mode, requires `python-flint`; no `numpy`, zero `assert`) executes all exact stdlib checks above, independently verifies $D(t) > 0$ on $[960, \infty)$ via FLINT complex root isolation, certifies $Q(t) > 0$ across the entire compact zone $[t_1, 960]$ (hence $F(x) = e^{-\pi x^2} Q(2\pi x^2) > 0$ for all $x$ with $2\pi x^2 \in [t_1, 960]$) via Arb Taylor-shift ball enclosures, and rejects all adversarial negative controls (including an interior planted dip inside $[3, 40]$ with strictly positive endpoints).
- Positivity of $P(t) \ge 0$ on $[960, \infty)$ is relied upon conditionally on the upstream `[BCK2026]` (`v1.0.0`, `doi:10.5281/zenodo.24581721`) Lean 4 tail proof inside `NextProof.projected_rational_upper` for the redistributed unmodified witness `BCK-degree-16384.json` (Apache-2.0); this package does not independently re-certify $P(t) \ge 0$ on $[960, \infty)$.

---

## 6. References

- **[GGSTW2025]** B. Georgiev, J. Gómez-Serrano, T. Tao, A. Z. Wagner. *Mathematical exploration and discovery at scale*, Problem 6.11. `arXiv:2511.02864` (2025).
- **[Tom2026]** T. S. Tomar. *Bounds for the sign uncertainty constant in dimension one*, version 6 (2026). Zenodo DOI: `10.5281/zenodo.23716092`; Lean proofs: `github.com/tejasvi/sign-uncertainty-constant/tree/v6`.
- **[BCK2026]** BCK Sign Uncertainty Lean 4 Project. *A Lean 4 upper bound for the one-dimensional sign uncertainty constant*, version 1.0.0 (2026). Zenodo DOI: `10.5281/zenodo.24581721`; code & Lean proofs: `github.com/Hallllllll/bck-sign-uncertainty-1d-lean4/tree/v1.0.0` (Apache-2.0).
- **[LaV2026]** A. LaVerdi. *Upper bound $C_{93} \le 60697561264267627/200000000000000000 = 0.303487806321338135$ via dyadic Laguerre perturbation* (2026). `github.com/alexanderlvdi/verified-results/tree/fbfaaf3b7cd3bfb419db6e7885b531a00d528b8b/24-sign-uncertainty-c93`.
