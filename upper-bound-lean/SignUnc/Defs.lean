module

/-
Adapted from Tejasvi Singh Tomar's `sign-uncertainty-constant` (v6, Apache License, Version 2.0).
Modified by G. Du, 2026, for Lean 4.36.0 and new certificate parameters; see NOTICE.
-/

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import SignUnc.TaylorN

@[expose] public section


open MeasureTheory Set Complex Real
open scoped FourierTransform ENNReal

namespace SignUnc

noncomputable def ft (f : ℝ → ℝ) : ℝ → ℂ := 𝓕 (fun x => (f x : ℂ))

noncomputable def A (f : ℝ → ℂ) : ℝ≥0∞ :=
  ⨅ (r : ℝ) (_ : 0 < r ∧ ∀ x : ℝ, r ≤ |x| → (f x).im = 0 ∧ 0 ≤ (f x).re), ENNReal.ofReal r

def ClassA (f : ℝ → ℝ) : Prop :=
  Continuous f ∧ Integrable f ∧ Integrable (ft f) ∧ (∀ x, f (-x) = f x) ∧ f 0 ≤ 0 ∧
    (ft f 0).re ≤ 0 ∧ f ≠ 0

noncomputable def Aplus2 : ℝ≥0∞ := ⨅ (f : ℝ → ℝ) (_ : ClassA f), A (fun x => (f x : ℂ)) * A (ft f)

noncomputable def Aplus : ℝ≥0∞ := Aplus2 ^ (1/2 : ℝ)

def Class611 (f : ℝ → ℝ) : Prop :=
  Integrable f ∧ ContinuousAt f 0 ∧ (∀ x, f (-x) = f x) ∧ f 0 < 0 ∧ (ft f 0).re < 0

noncomputable def C611 : ℝ≥0∞ := ⨅ (f : ℝ → ℝ) (_ : Class611 f), A (fun x => (f x : ℂ)) * A (ft f)

def MainStatement : Prop :=
  ENNReal.ofReal ((2751/5000 : ℝ) ^ 2) < Aplus2 ∧ Aplus2 ≤ ENNReal.ofReal ((5509/10000 : ℝ) ^ 2) ∧
  ENNReal.ofReal ((2751/5000 : ℝ) ^ 2) < C611 ∧ C611 ≤ ENNReal.ofReal ((5509/10000 : ℝ) ^ 2)

def UpperStatement : Prop :=
  Aplus2 ≤ ENNReal.ofReal ((5509/10000 : ℝ) ^ 2) ∧ C611 ≤ ENNReal.ofReal ((5509/10000 : ℝ) ^ 2)

def LowerStatementWeak : Prop :=
  ENNReal.ofReal ((2751/5000 : ℝ) ^ 2) ≤ Aplus2 ∧ ENNReal.ofReal ((2751/5000 : ℝ) ^ 2) ≤ C611

def Sr (r : ℝ) : Prop :=
  ∀ g : ℝ → ℝ, Continuous g → Integrable g → (∀ x, g (-x) = g x) → ft g = (fun x => (g x : ℂ)) →
    g 0 ≤ 0 → (∀ x, r < |x| → 0 ≤ g x) → g = 0

def ExtremizerHyp : Prop :=
  ∃ g : ℝ → ℝ, Continuous g ∧ Integrable g ∧ (∀ x, g (-x) = g x) ∧ ft g = (fun x => (g x : ℂ)) ∧
    g 0 = 0 ∧ g ≠ 0 ∧ A (fun x => (g x : ℂ)) * A (fun x => (g x : ℂ)) = Aplus2

end SignUnc
