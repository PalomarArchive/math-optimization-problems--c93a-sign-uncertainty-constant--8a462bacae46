module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
import SignUnc.SwarUpper


@[expose] public section

namespace SignUncertaintyC93aUB

open Real Complex MeasureTheory

noncomputable def fourier1D (f : ℝ → ℝ) (ξ : ℝ) : ℂ :=
  ∫ x : ℝ, Complex.exp (-(2 * (π : ℂ) * (x : ℂ) * (ξ : ℂ)) * Complex.I) * (f x : ℂ)

noncomputable def fourierRe (f : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  (fourier1D f ξ).re

noncomputable def signRadius (f : ℝ → ℝ) : ℝ :=
  sInf { r : ℝ | 0 < r ∧ ∀ x : ℝ, r ≤ |x| → 0 ≤ f x }

def Admissible (f : ℝ → ℝ) : Prop :=
  Continuous f ∧
  Integrable f volume ∧
  Integrable (fourier1D f) volume ∧
  (∀ x : ℝ, f (-x) = f x) ∧
  (∃ x : ℝ, f x ≠ 0) ∧
  f 0 ≤ 0 ∧
  fourierRe f 0 ≤ 0 ∧
  (∀ ξ : ℝ, (fourier1D f ξ).im = 0)

noncomputable def c93aConst : ℝ :=
  sInf { v : ℝ | ∃ f : ℝ → ℝ, Admissible f ∧
    (∃ r > 0, ∀ x : ℝ, r ≤ |x| → 0 ≤ f x) ∧
    (∃ s > 0, ∀ ξ : ℝ, s ≤ |ξ| → 0 ≤ fourierRe f ξ) ∧
    v = signRadius f * signRadius (fourierRe f) }

noncomputable def c93aUbTarget : ℝ :=
  (758066089 : ℝ) / (2500000000 : ℝ)

private lemma fourier1D_eq_ft (f : ℝ → ℝ) : fourier1D f = SignUnc.ft f := by
  ext ξ
  unfold fourier1D SignUnc.ft
  simp only [Real.fourier_eq, Circle.smul_def, Real.fourierChar_apply, Real.inner_apply, smul_eq_mul]
  congr 1; ext x
  congr 2
  push_cast; ring

private lemma signRadius_nonneg (f : ℝ → ℝ) : 0 ≤ signRadius f :=
  Real.sInf_nonneg fun _ hr => hr.1.le

theorem c93a_upper_bound : c93aConst ≤ c93aUbTarget := by
  have hL := SignUnc.Swar.allTriples_pos
  have h0 := SignUnc.Swar.allTriples_g0_neg
  have hpos := SignUnc.Swar.allTriples_pos_of_ge
  set L := SignUnc.Swar.allTriples
  set g := SignUnc.gsum L
  set r : ℝ := (27533 : ℝ) / (50000 : ℝ)
  have hr : 0 < r := by positivity
  have hgn : ∀ x : ℝ, r ≤ |x| → 0 ≤ g x := fun x hx => by
    have hge := (hpos |x| hx).le
    rcases le_or_gt 0 x with h | h
    · simpa [abs_of_nonneg h] using hge
    · simpa [g, abs_of_neg h, SignUnc.gsum_neg] using hge
  have hft : fourier1D g = fun ξ => (g ξ : ℂ) := by
    rw [fourier1D_eq_ft]; exact SignUnc.ft_gsum L hL
  have hfre : fourierRe g = g := by ext ξ; simp [fourierRe, hft]
  have hadm : Admissible g := by
    refine ⟨SignUnc.continuous_gsum L, SignUnc.integrable_gsum L hL, ?_,
      SignUnc.gsum_neg L, ⟨0, h0.ne⟩, h0.le, ?_, ?_⟩
    · rw [hft]; exact (SignUnc.integrable_gsum L hL).ofReal
    · rw [hfre]; exact h0.le
    · intro ξ; simp [hft]
  have hbdd : BddBelow { v : ℝ | ∃ f : ℝ → ℝ, Admissible f ∧
      (∃ r' > 0, ∀ x : ℝ, r' ≤ |x| → 0 ≤ f x) ∧
      (∃ s' > 0, ∀ ξ : ℝ, s' ≤ |ξ| → 0 ≤ fourierRe f ξ) ∧
      v = signRadius f * signRadius (fourierRe f) } := by
    refine ⟨0, ?_⟩
    rintro _ ⟨f, _, _, _, rfl⟩
    exact mul_nonneg (signRadius_nonneg f) (signRadius_nonneg (fourierRe f))
  have hsr : signRadius g ≤ r :=
    csInf_le ⟨0, fun _ h => h.1.le⟩ ⟨hr, hgn⟩
  have hle : c93aConst ≤ signRadius g * signRadius (fourierRe g) :=
    csInf_le hbdd ⟨g, hadm, ⟨r, hr, hgn⟩, ⟨r, hr, by rwa [hfre]⟩, rfl⟩
  have hsq : r * r = c93aUbTarget := by norm_num [r, c93aUbTarget]
  rw [hfre] at hle
  have hmul : signRadius g * signRadius g ≤ r * r :=
    mul_self_le_mul_self (signRadius_nonneg g) hsr
  linarith

end SignUncertaintyC93aUB
