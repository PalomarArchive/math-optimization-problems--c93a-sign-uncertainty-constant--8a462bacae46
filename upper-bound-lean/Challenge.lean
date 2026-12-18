module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Positive Sign Uncertainty Constant Upper Bound in Dimension 1 (`C_{93a}`) — Challenge Specification

Following Bourgain–Clozel–Kahane (2010), Gonçalves–Oliveira e Silva–Steinerberger (2017), and
`teorth/optimizationproblems` Row `93a`:
- Uses the 1D Fourier transform with kernel `e^{-2π i x ξ}`:
  `fourier1D f ξ = ∫ x : ℝ, Complex.exp (-(2 * π * x * ξ) * I) * (f x : ℂ)`.
- For a real function `f : ℝ → ℝ`, `signRadius f` is the infimum of `r > 0` such that
  `f x ≥ 0` whenever `|x| ≥ r`.
- `c93aConst = A_+(1)^2` is the infimum of `signRadius f * signRadius (fourierRe f)` over
  nonzero, real-valued, even, continuous, integrable functions `f` with integrable Fourier transform
  and `f 0 ≤ 0`, `fourierRe f 0 ≤ 0`.
- Certifies `c93aConst ≤ c93aUbTarget = 758066089 / 2500000000 = 0.3032264356`.
-/

@[expose] public section

namespace SignUncertaintyC93aUB

open Real Complex MeasureTheory

/-- 1D Fourier transform with kernel `e^{-2π i x ξ}`. -/
noncomputable def fourier1D (f : ℝ → ℝ) (ξ : ℝ) : ℂ :=
  ∫ x : ℝ, Complex.exp (-(2 * (π : ℂ) * (x : ℂ) * (ξ : ℂ)) * Complex.I) * (f x : ℂ)

/-- Real part of the 1D Fourier transform `∫ x, e^{-2π i x ξ} f(x) dx`. -/
noncomputable def fourierRe (f : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  (fourier1D f ξ).re

/-- Radius of eventual nonnegativity `A(f) = inf { r > 0 | ∀ x, |x| ≥ r → f x ≥ 0 }`. -/
noncomputable def signRadius (f : ℝ → ℝ) : ℝ :=
  sInf { r : ℝ | 0 < r ∧ ∀ x : ℝ, r ≤ |x| → 0 ≤ f x }

/-- Admissible test function for the 1D positive-sign uncertainty principle (`C_{93a}`). -/
def Admissible (f : ℝ → ℝ) : Prop :=
  Continuous f ∧
  Integrable f volume ∧
  Integrable (fourier1D f) volume ∧
  (∀ x : ℝ, f (-x) = f x) ∧
  (∃ x : ℝ, f x ≠ 0) ∧
  f 0 ≤ 0 ∧
  fourierRe f 0 ≤ 0 ∧
  (∀ ξ : ℝ, (fourier1D f ξ).im = 0)

/-- The 1D squared positive-sign uncertainty constant `C_{93a} = A_+(1)^2`. -/
noncomputable def c93aConst : ℝ :=
  sInf { v : ℝ | ∃ f : ℝ → ℝ, Admissible f ∧
    (∃ r > 0, ∀ x : ℝ, r ≤ |x| → 0 ≤ f x) ∧
    (∃ s > 0, ∀ ξ : ℝ, s ≤ |ξ| → 0 ≤ fourierRe f ξ) ∧
    v = signRadius f * signRadius (fourierRe f) }

/-- Target rational upper bound `758066089 / 2500000000 = 0.3032264356`. -/
noncomputable def c93aUbTarget : ℝ :=
  (758066089 : ℝ) / (2500000000 : ℝ)

/-- Certified upper bound for `C_{93a}`: `A_+(1)^2 ≤ 758066089 / 2500000000`. -/
theorem c93a_upper_bound : c93aConst ≤ c93aUbTarget := by
  sorry

end SignUncertaintyC93aUB
