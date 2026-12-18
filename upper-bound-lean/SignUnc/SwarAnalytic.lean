module


public import SUCert.SwarEval
public import SignUnc.SwarSound
public import SignUnc.PolySound
public import SignUnc.TaylorK
public import SignUnc.Jets
public import SignUnc.Tail
public import SignUnc.Ival.SoundTrig

@[expose] public section

namespace SignUnc.Swar

open Finset BigOperators Real Complex SignUnc SignUnc.Chk Ival.Ball


structure SGroup where
  an : Nat
  ad : Nat
  k0 : Nat
  sd : Nat
  len : Nat
  cp : Nat
  cm : Nat

noncomputable def SGroup.aR (G : SGroup) : ℝ := (G.an : ℝ) / G.ad
noncomputable def SGroup.sR (G : SGroup) (k : ℕ) : ℝ := ((G.k0 + k : ℕ) : ℝ) / G.sd
noncomputable def SGroup.cR (G : SGroup) (k : ℕ) : ℝ := (laneInt 80 G.cp G.cm k : ℝ) / 2 ^ 48

noncomputable def SGroup.toTriples (G : SGroup) : List (ℝ × ℝ × ℝ) :=
  (List.range G.len).map fun k => (G.aR, G.sR k, G.cR k)

noncomputable def SGroup.spatial (G : SGroup) (y : ℝ) : ℝ :=
  ∑ k ∈ range G.len, G.cR k * gb G.aR (G.sR k) y

noncomputable def SGroup.fourier (G : SGroup) (y : ℝ) : ℝ :=
  ∑ k ∈ range G.len, G.cR k * gbh G.aR (G.sR k) y

lemma gsum_append' (l1 l2 : List (ℝ × ℝ × ℝ)) (y : ℝ) :
    gsum (l1 ++ l2) y = gsum l1 y + gsum l2 y := by
  induction l1 with
  | nil => simp [gsum]
  | cons x xs ih => simp [gsum, ih, add_assoc]

lemma gsum_map_range (n : ℕ) (f : ℕ → ℝ × ℝ × ℝ) (y : ℝ) :
    gsum ((List.range n).map f) y =
      ∑ k ∈ range n, (f k).2.2 * (gb (f k).1 (f k).2.1 y + gbh (f k).1 (f k).2.1 y) := by
  induction n with
  | zero => simp [gsum]
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, gsum_append', ih, Finset.sum_range_succ]
    simp [gsum]

lemma SGroup.gsum_eq (G : SGroup) (y : ℝ) :
    gsum G.toTriples y = G.spatial y + G.fourier y := by
  unfold toTriples spatial fourier
  rw [gsum_map_range, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => by ring

lemma gsum_flatMap_SGroup (Gs : List SGroup) (y : ℝ) :
    gsum (Gs.flatMap SGroup.toTriples) y = (Gs.map fun G => G.spatial y + G.fourier y).sum := by
  induction Gs with
  | nil => simp [gsum]
  | cons G Gs ih =>
    rw [List.flatMap_cons, gsum_append', G.gsum_eq, ih, List.map_cons, List.sum_cons]


theorem checkShiftW_sound (Wa Wz P tol : Nat) :
    ∀ (n ap am zp zm : Nat),
      checkShiftW Wa Wz (laneMask Wa) (laneMask Wz) P tol n ap am zp zm = true →
      ∀ j < n, |laneInt Wa ap am j - laneInt Wz zp zm j * (2 ^ P : Int)| ≤ tol
  | 0, _, _, _, _, _, j, hj => by omega
  | n + 1, ap, am, zp, zm, h, j, hj => by
    simp only [checkShiftW, Bool.and_eq_true] at h
    cases j with
    | zero =>
      have habs := abs_nat_sub_le h.1
      simp only [Nat.shiftLeft_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at habs
      unfold laneInt lane; simp only [Nat.zero_mul, Nat.shiftRight_zero]
      convert habs using 2; ring
    | succ m =>
      have ih := checkShiftW_sound Wa Wz P tol n _ _ _ _ h.2 m (by omega)
      simpa only [laneInt, lane_shiftRight] using ih

lemma sumAbsStream_add (W m : Nat) :
    ∀ (n ap am acc : Nat), sumAbsStream W m n ap am acc = acc + sumAbsStream W m n ap am 0
  | 0, _, _, acc => by simp [sumAbsStream]
  | n + 1, ap, am, acc => by
    simp only [sumAbsStream]
    rw [sumAbsStream_add W m n _ _ (acc + (ap &&& m) + (am &&& m)),
        sumAbsStream_add W m n _ _ (0 + (ap &&& m) + (am &&& m))]
    omega

theorem sum_abs_laneInt_le (W : Nat) :
    ∀ (n ap am : Nat),
      (∑ k ∈ range n, |(laneInt W ap am k : ℝ)|) ≤ (sumAbsStream W (laneMask W) n ap am 0 : ℝ)
  | 0, _, _ => by simp [sumAbsStream]
  | n + 1, ap, am => by
    rw [Finset.sum_range_succ', sumAbsStream, sumAbsStream_add]
    have h0 : |(laneInt W ap am 0 : ℝ)| ≤ (((ap &&& laneMask W) + (am &&& laneMask W) : Nat) : ℝ) := by
      unfold laneInt lane; simp only [Nat.zero_mul, Nat.shiftRight_zero, Int.cast_sub, Int.cast_natCast, Nat.cast_add]
      rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (ap &&& laneMask W), Nat.cast_nonneg (α := ℝ) (am &&& laneMask W)]
    have ih := sum_abs_laneInt_le W n (ap >>> W) (am >>> W)
    have hrest : ∑ k ∈ range n, |(laneInt W ap am (k + 1) : ℝ)| =
        ∑ k ∈ range n, |(laneInt W (ap >>> W) (am >>> W) k : ℝ)| := by
      refine Finset.sum_congr rfl fun k _ => by simp only [laneInt, lane_shiftRight]
    push_cast at h0 ⊢; linarith


theorem ecoef_nonneg {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) : ∀ j, 0 ≤ ecoef A B j := by
  intro j; induction j using Nat.strong_induction_on with
  | _ j ih =>
    match j with
    | 0 => simp
    | 1 => simpa using hA
    | j + 2 =>
      rw [ecoef_succ_succ]
      exact div_nonneg (add_nonneg (mul_nonneg hA (ih _ (by omega))) (mul_nonneg (by linarith) (ih _ (by omega)))) (by positivity)

theorem abs_ecoef_le {α β A B : ℝ} (hA : |α| ≤ A) (hB : |β| ≤ B) : ∀ j, |ecoef α β j| ≤ ecoef A B j := by
  have hA0 : 0 ≤ A := (abs_nonneg _).trans hA
  have hB0 : 0 ≤ B := (abs_nonneg _).trans hB
  intro j; induction j using Nat.strong_induction_on with
  | _ j ih =>
    match j with
    | 0 => simp
    | 1 => simpa using hA
    | j + 2 =>
      rw [ecoef_succ_succ, ecoef_succ_succ, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (j : ℝ) + 2)]
      gcongr
      calc |α * ecoef α β (j + 1) + 2 * β * ecoef α β j|
          ≤ |α * ecoef α β (j + 1)| + |2 * β * ecoef α β j| := abs_add_le _ _
        _ = |α| * |ecoef α β (j + 1)| + 2 * |β| * |ecoef α β j| := by rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ A * ecoef A B (j + 1) + 2 * B * ecoef A B j := by
            have := mul_le_mul hA (ih (j + 1) (by omega)) (abs_nonneg _) hA0
            have := mul_le_mul (show 2 * |β| ≤ 2 * B by linarith) (ih j (by omega)) (abs_nonneg _) (by linarith)
            linarith

theorem ecoef_scale (c α β : ℝ) : ∀ j, ecoef (c * α) (c ^ 2 * β) j = c ^ j * ecoef α β j := by
  intro j; induction j using Nat.strong_induction_on with
  | _ j ih =>
    match j with
    | 0 => simp
    | 1 => simp
    | j + 2 =>
      rw [ecoef_succ_succ, ecoef_succ_succ, ih (j + 1) (by omega), ih j (by omega)]
      have hd : ((j : ℝ) + 2) ≠ 0 := by positivity
      field_simp; ring

theorem gauss_taylor_err {a s y0 η A B dmin : ℝ} (ha : 0 ≤ a) (hη : 0 ≤ η) (hdmin : 0 ≤ dmin)
    (hA : ∀ x ∈ Set.Icc (y0 - η) (y0 + η), |2 * π * a * (x - s) * η| ≤ A)
    (hB : π * a * η ^ 2 ≤ B)
    (hd : ∀ x ∈ Set.Icc (y0 - η) (y0 + η), dmin ≤ |x - s|)
    (m : ℕ) {u : ℝ} (hu : |u| ≤ 1) :
    |Real.exp (-π * a * (y0 + η * u - s) ^ 2) -
      ∑ p ∈ range (m + 1),
        (Real.exp (-π * a * (y0 - s) ^ 2) * ecoef (-2 * π * a * (y0 - s) * η) (-π * a * η ^ 2) p) * u ^ p| ≤
      Real.exp (-π * a * dmin ^ 2) * ecoef A B (m + 1) := by
  let T : ℕ → ℝ → ℝ := fun p x =>
    Real.exp (-π * a * (x - s) ^ 2) * ecoef (-2 * π * a * (x - s)) (-π * a) p
  have hT_eq : ∀ p x, T p x = tau 1 (-π * (a : ℂ)) (2 * π * (a : ℂ) * s) (-π * (a : ℂ) * s ^ 2) p x := by
    intro p x
    unfold T tau
    have hq : -π * (a : ℂ) * (x : ℂ) ^ 2 + 2 * π * (a : ℂ) * s * x + -π * (a : ℂ) * s ^ 2 =
        ((-π * a * (x - s) ^ 2 : ℝ) : ℂ) := by push_cast; ring
    have ha1 : 2 * (-π * (a : ℂ)) * x + 2 * π * (a : ℂ) * s = ((-2 * π * a * (x - s) : ℝ) : ℂ) := by
      push_cast; ring
    have hb1 : -π * (a : ℂ) = ((-π * a : ℝ) : ℂ) := by push_cast; ring
    rw [hq, ha1, hb1, one_mul, ← Complex.ofReal_exp]
    have hec_re : Complex.ofRealHom (ecoef (-2 * π * a * (x - s) : ℝ) (-π * a : ℝ) p) =
        ecoef ((-2 * π * a * (x - s) : ℝ) : ℂ) ((-π * a : ℝ) : ℂ) p := ecoef_map Complex.ofRealHom _ _ p
    rw [← hec_re]
    simp only [Complex.ofRealHom_eq_coe, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hderiv : ∀ p ≤ m, ∀ x, HasDerivAt (T p) (((p : ℝ) + 1) * T (p + 1) x) x := by
    intro p _ x
    have hfun : T p = tau 1 (-π * (a : ℂ)) (2 * π * (a : ℂ) * s) (-π * (a : ℂ) * s ^ 2) p :=
      funext (hT_eq p)
    rw [hfun, hT_eq (p + 1)]
    exact hasDerivAt_tau 1 (-π * (a : ℂ)) (2 * π * (a : ℂ) * s) (-π * (a : ℂ) * s ^ 2) p x
  rcases eq_or_lt_of_le hη with rfl | hηp
  · simp only [zero_mul, add_zero, mul_zero, zero_pow (by norm_num : 2 ≠ 0)]
    rw [Finset.sum_range_succ']
    have hz : ∑ k ∈ range m, Real.exp (-π * a * (y0 - s) ^ 2) * ecoef 0 0 (k + 1) * u ^ (k + 1) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      have he0 : ∀ j, ecoef (0 : ℝ) 0 (j + 1) = 0 := by
        intro j; induction j using Nat.strong_induction_on with
        | _ j ih => match j with
          | 0 => simp
          | 1 => simp [ecoef_succ_succ]
          | j + 2 => rw [ecoef_succ_succ, ih (j + 1) (by omega), ih j (by omega)]; simp
      simp [he0 k]
    rw [hz, zero_add, pow_zero, mul_one, ecoef_zero, mul_one, sub_self, abs_zero]
    have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA y0 ⟨by linarith, by linarith⟩)
    exact mul_nonneg (Real.exp_nonneg _) (ecoef_nonneg hA0 (by linarith) _)
  · let M := Real.exp (-π * a * dmin ^ 2) * ecoef A B (m + 1) / η ^ (m + 1)
    have hM : ∀ x ∈ Set.Icc (y0 - η) (y0 + η), |T (m + 1) x| ≤ M := by
      intro x hx
      unfold T M
      rw [abs_mul, abs_of_pos (Real.exp_pos _), le_div_iff₀ (by positivity)]
      have hsc : η ^ (m + 1) * |ecoef (-2 * π * a * (x - s)) (-π * a) (m + 1)| =
          |ecoef (-2 * π * a * (x - s) * η) (-π * a * η ^ 2) (m + 1)| := by
        rw [← abs_of_pos (pow_pos hηp (m + 1)), ← abs_mul, ← ecoef_scale]; ring_nf
      rw [mul_assoc, mul_comm |ecoef (-2 * π * a * (x - s)) (-π * a) (m + 1)| _, hsc]
      have hexp : Real.exp (-π * a * (x - s) ^ 2) ≤ Real.exp (-π * a * dmin ^ 2) := by
        apply Real.exp_le_exp.mpr
        have hsq : dmin ^ 2 ≤ (x - s) ^ 2 := by
          rw [← sq_abs (x - s)]; exact pow_le_pow_left₀ hdmin (hd x hx) 2
        have hpa : 0 ≤ π * a := by positivity
        nlinarith
      have hec : |ecoef (-2 * π * a * (x - s) * η) (-π * a * η ^ 2) (m + 1)| ≤ ecoef A B (m + 1) := by
        apply abs_ecoef_le
        · rw [show -2 * π * a * (x - s) * η = -(2 * π * a * (x - s) * η) by ring, abs_neg]; exact hA x hx
        · rw [show -π * a * η ^ 2 = -(π * a * η ^ 2) by ring, abs_neg, abs_of_nonneg (by positivity)]; exact hB
      exact mul_le_mul hexp hec (abs_nonneg _) (Real.exp_nonneg _)
    have hy : y0 + η * u ∈ Set.Icc (y0 - η) (y0 + η) := by
      rw [Set.mem_Icc]; rw [abs_le] at hu; constructor <;> nlinarith
    have hk := taylorK hderiv hM (y0 + η * u) hy
    have hnp : npoly T y0 m (y0 + η * u) = ∑ p ∈ range (m + 1),
        (Real.exp (-π * a * (y0 - s) ^ 2) * ecoef (-2 * π * a * (y0 - s) * η) (-π * a * η ^ 2) p) * u ^ p := by
      unfold npoly T
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [show y0 + η * u - y0 = η * u by ring, mul_pow,
          show Real.exp (-π * a * (y0 - s) ^ 2) * ecoef (-2 * π * a * (y0 - s)) (-π * a) p * (η ^ p * u ^ p) =
            Real.exp (-π * a * (y0 - s) ^ 2) * (η ^ p * ecoef (-2 * π * a * (y0 - s)) (-π * a) p) * u ^ p by ring,
          ← ecoef_scale]
      ring_nf
    rw [hnp] at hk
    simp only [T, ecoef_zero, mul_one, show y0 + η * u - y0 = η * u by ring] at hk
    refine hk.trans ?_
    unfold M
    rw [abs_mul, abs_of_pos hηp, mul_pow, div_mul_eq_mul_div,
        show Real.exp (-π * a * dmin ^ 2) * ecoef A B (m + 1) * (η ^ (m + 1) * |u| ^ (m + 1)) / η ^ (m + 1) =
          Real.exp (-π * a * dmin ^ 2) * ecoef A B (m + 1) * |u| ^ (m + 1) by field_simp]
    have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA y0 ⟨by linarith, by linarith⟩)
    have hB0 : 0 ≤ B := (show (0 : ℝ) ≤ π * a * η ^ 2 by positivity).trans hB
    exact mul_le_of_le_one_right (mul_nonneg (Real.exp_nonneg _) (ecoef_nonneg hA0 hB0 _)) (pow_le_one₀ (abs_nonneg _) hu)

theorem cos_taylor_err {s y0 η : ℝ} (hη : 0 ≤ η) (m : ℕ) {u : ℝ} (hu : |u| ≤ 1) :
    |Real.cos (2 * π * s * (y0 + η * u)) -
      ∑ p ∈ range (m + 1),
        (((I * ((2 * π * s * η : ℝ) : ℂ)) ^ p / (p.factorial : ℂ)) *
          Complex.exp (2 * π * I * (s : ℂ) * (y0 : ℂ))).re * u ^ p| ≤
      |2 * π * s * η| ^ (m + 1) / ((m + 1).factorial : ℝ) := by
  let ω : ℝ := 2 * π * s
  let T : ℕ → ℝ → ℝ := fun p x =>
    (((I * (ω : ℂ)) ^ p / (p.factorial : ℂ)) * Complex.exp (I * (ω : ℂ) * (x : ℂ))).re
  have hderiv : ∀ p ≤ m, ∀ x, HasDerivAt (T p) (((p : ℝ) + 1) * T (p + 1) x) x := by
    intro p _ x
    have hx := hasDerivAt_ofReal' x
    have he := (hx.const_mul (I * (ω : ℂ))).cexp.const_mul ((I * (ω : ℂ)) ^ p / (p.factorial : ℂ))
    have hr := hasDerivAt_re_comp he
    refine hr.congr_deriv ?_
    unfold T
    rw [show (((p : ℝ) + 1) * _) = ((((p : ℝ) + 1 : ℝ) : ℂ) * _).re from (Complex.re_ofReal_mul _ _).symm]
    congr 1; rw [Nat.factorial_succ, pow_succ]; push_cast
    have hf : ((p.factorial : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
    have hp1 : ((p : ℂ) + 1) ≠ 0 := by exact_mod_cast (show p + 1 ≠ 0 by omega)
    field_simp
  have hM : ∀ x ∈ Set.Icc (y0 - η) (y0 + η), |T (m + 1) x| ≤ |ω| ^ (m + 1) / ((m + 1).factorial : ℝ) := by
    intro x _
    unfold T
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        show I * (ω : ℂ) * (x : ℂ) = ((ω * x : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_natCast]
  have hy : y0 + η * u ∈ Set.Icc (y0 - η) (y0 + η) := by
    rw [Set.mem_Icc]; rw [abs_le] at hu; constructor <;> nlinarith
  have hk := taylorK hderiv hM (y0 + η * u) hy
  have h0 : T 0 (y0 + η * u) = Real.cos (2 * π * s * (y0 + η * u)) := by
    unfold T; simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
    rw [show I * (ω : ℂ) * ((y0 + η * u : ℝ) : ℂ) = ((ω * (y0 + η * u) : ℝ) : ℂ) * I by push_cast; ring,
        Complex.exp_ofReal_mul_I_re]
  have hnp : npoly T y0 m (y0 + η * u) = ∑ p ∈ range (m + 1),
      (((I * ((2 * π * s * η : ℝ) : ℂ)) ^ p / (p.factorial : ℂ)) *
        Complex.exp (2 * π * I * (s : ℂ) * (y0 : ℂ))).re * u ^ p := by
    unfold npoly T
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [show y0 + η * u - y0 = η * u by ring, mul_pow]
    have hc : (((I * ((2 * π * s * η : ℝ) : ℂ)) ^ p / (p.factorial : ℂ)) *
        Complex.exp (2 * π * I * (s : ℂ) * (y0 : ℂ))) =
        ((η ^ p : ℝ) : ℂ) * (((I * (ω : ℂ)) ^ p / (p.factorial : ℂ)) * Complex.exp (I * (ω : ℂ) * (y0 : ℂ))) := by
      dsimp only [ω]; push_cast; rw [mul_pow, mul_pow]; ring
    rw [hc, Complex.re_ofReal_mul]; ring
  rw [h0, hnp] at hk
  refine hk.trans ?_
  rw [show y0 + η * u - y0 = η * u by ring, abs_mul η u, abs_of_nonneg hη, mul_pow,
      show |2 * π * s * η| = |2 * π * s| * η by rw [abs_mul, abs_of_nonneg hη],
      mul_pow, div_mul_eq_mul_div]
  dsimp only [ω]
  have h1 : |2 * π * s| ^ (m + 1) * (η ^ (m + 1) * |u| ^ (m + 1)) ≤
      |2 * π * s| ^ (m + 1) * (η ^ (m + 1) * 1) := by
    gcongr; exact pow_le_one₀ (abs_nonneg _) hu
  rw [mul_one] at h1
  exact div_le_div_of_nonneg_right h1 (by positivity)


theorem polyCheck_sound : ∀ (fuel : ℕ) (bs : List ℤ) (K : ℕ),
    polyCheck fuel bs K = true → ∀ {u : ℝ}, |u| ≤ 1 → (K : ℝ) < peval bs u
  | 0, bs, K, h, u, hu => by
    unfold polyCheck at h
    match bs with
    | [] => simp at h
    | [b0] =>
      rw [decide_eq_true_eq] at h
      simp only [peval_cons, peval_nil, mul_zero, add_zero]
      exact_mod_cast h
    | [b0, b1] =>
      have hq := quadNodeOK_sound h hu (show |(0 : ℝ)| ≤ ((0 : ℕ) : ℝ) by simp)
      simp only [peval_cons, peval_nil, mul_zero, add_zero, Int.cast_zero, zero_mul] at hq ⊢
      linarith
    | b0 :: b1 :: b2 :: rest =>
      have hrem : |u ^ 3 * peval rest u| ≤ (((rest.map Int.natAbs).sum : ℕ) : ℝ) := by
        rw [abs_mul, abs_pow]
        calc |u| ^ 3 * |peval rest u| ≤ 1 * |peval rest u| := mul_le_mul_of_nonneg_right (pow_le_one₀ (abs_nonneg _) hu) (abs_nonneg _)
          _ ≤ _ := by rw [one_mul]; exact abs_peval_le rest hu
      have hq := quadNodeOK_sound h hu hrem
      simp only [peval_cons]; linarith
  | fuel + 1, bs, K, h, u, hu => by
    simp only [polyCheck, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h0 | ⟨hl, hr⟩
    · exact polyCheck_sound 0 bs K h0 hu
    · cases bs with
      | nil =>
        have := polyCheck_sound fuel [] (K * (1 <<< (0 - 1))) hl (u := 0) (by simp)
        simp only [peval_nil] at this; linarith [Nat.cast_nonneg (α := ℝ) (K * (1 <<< 0))]
      | cons c cs =>
        set m := cs.length
        have hlen : (c :: cs).length = m + 1 := rfl
        have h2m : (0 : ℝ) < 2 ^ m := by positivity
        have hK2 : ((K * (1 <<< m) : ℕ) : ℝ) = (K : ℝ) * 2 ^ m := by
          rw [shiftLeft_one_eq]; push_cast; ring
        have hml : (c :: cs).length - 1 = m := rfl
        rw [hml] at hl hr
        rcases le_total u 0 with hu0 | hu0
        · set v : ℝ := 2 * u + 1
          have hv : |v| ≤ 1 := by rw [abs_le] at hu ⊢; constructor <;> linarith
          have hp := polyCheck_sound fuel _ _ hl hv
          rw [peval_tshift, show v + ((-1 : ℤ) : ℝ) = 2 ^ 1 * u by dsimp [v]; push_cast; ring,
              show scaleAux 1 m (c :: cs) = scaleAux 1 (1 * m) (c :: cs) by rw [one_mul],
              peval_scaleAux_node m 1 (c :: cs) hlen u, hK2, one_mul] at hp
          nlinarith
        · set v : ℝ := 2 * u - 1
          have hv : |v| ≤ 1 := by rw [abs_le] at hu ⊢; constructor <;> linarith
          have hp := polyCheck_sound fuel _ _ hr hv
          rw [peval_tshift, show v + ((1 : ℤ) : ℝ) = 2 ^ 1 * u by dsimp [v]; push_cast; ring,
              show scaleAux 1 m (c :: cs) = scaleAux 1 (1 * m) (c :: cs) by rw [one_mul],
              peval_scaleAux_node m 1 (c :: cs) hlen u, hK2, one_mul] at hp
          nlinarith

lemma peval_scaleAsc (c : ℤ) : ∀ (bs : List ℤ) (pw : ℤ) (x : ℝ),
    peval (scaleAsc c pw bs) x = (pw : ℝ) * peval bs ((c : ℝ) * x)
  | [], _, _ => by simp [scaleAsc]
  | b :: bs, pw, x => by
    simp only [scaleAsc, peval_cons, Int.cast_mul, peval_scaleAsc c bs (pw * c) x]; ring

lemma peval_scaleDesc_node (c : ℤ) (hc : (c : ℝ) ≠ 0) : ∀ (bs : List ℤ) (e : ℕ) (x : ℝ),
    bs.length ≤ e + 1 → peval (scaleDesc c e bs) ((c : ℝ) * x) = (c : ℝ) ^ e * peval bs x
  | [], _, _, _ => by simp [scaleDesc]
  | [b], e, x, _ => by simp only [scaleDesc, peval_cons, peval_nil, mul_zero, add_zero, Int.cast_mul, Int.cast_pow]; ring
  | b :: b2 :: bs, 0, _, h => by simp at h
  | b :: b2 :: bs, e + 1, x, h => by
    have ih := peval_scaleDesc_node c hc (b2 :: bs) e x (by simp at h ⊢; omega)
    rw [show scaleDesc c (e + 1) (b :: b2 :: bs) = b * c ^ (e + 1) :: scaleDesc c e (b2 :: bs) from rfl,
        peval_cons, Int.cast_mul, Int.cast_pow, ih, peval_cons (c := b), pow_succ]
    ring

theorem polyCheckIcc_sound {fuel : ℕ} {lo den : ℤ} {bs : List ℤ} {K : ℕ}
    (h : polyCheckIcc fuel lo den bs K = true) {u : ℝ} (hu1 : (lo : ℝ) / den ≤ u) (hu2 : u ≤ 1) :
    (K : ℝ) < peval bs u := by
  unfold polyCheckIcc at h
  split_ifs at h with hc
  obtain ⟨hden, hlod⟩ := hc
  have hdenR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  rcases eq_or_lt_of_le hlod with rfl | hlt
  · have hu_eq : u = 1 := by
      have : (lo : ℝ) / (lo : ℝ) = 1 := div_self hdenR.ne'; linarith
    subst hu_eq
    have hp := polyCheck_sound fuel _ _ h (u := 0) (by simp)
    rw [peval_scaleAsc, peval_tshift] at hp
    simp only [Int.cast_one, one_mul, mul_zero, zero_add] at hp
    cases bs with
    | nil => simp [scaleDesc] at hp; linarith [Nat.cast_nonneg (α := ℝ) (K * (2 * lo).natAbs ^ 0)]
    | cons b bs' =>
      have hd2 : ((2 * lo : ℤ) : ℝ) ≠ 0 := by push_cast; linarith
      have he : ((lo + lo : ℤ) : ℝ) = ((2 * lo : ℤ) : ℝ) * 1 := by push_cast; ring
      have hlen : (b :: bs').length - 1 = bs'.length := rfl
      rw [hlen, he, peval_scaleDesc_node (2 * lo) hd2 (b :: bs') bs'.length 1 (by simp)] at hp
      have habs : (((2 * lo).natAbs : ℕ) : ℝ) = ((2 * lo : ℤ) : ℝ) := by
        rw [Nat.cast_natAbs, Int.cast_abs, abs_of_pos (by push_cast; linarith)]
      have hpos : (0 : ℝ) < ((2 * lo : ℤ) : ℝ) ^ bs'.length := by positivity
      simp only [Nat.cast_mul, Nat.cast_pow, habs] at hp
      nlinarith
  · have hdiff : (0 : ℝ) < (den : ℝ) - (lo : ℝ) := by
      have : (lo : ℝ) < (den : ℝ) := by exact_mod_cast hlt
      linarith
    set v : ℝ := (2 * (den : ℝ) * u - ((den : ℝ) + (lo : ℝ))) / ((den : ℝ) - (lo : ℝ))
    have hv : |v| ≤ 1 := by
      rw [abs_le, le_div_iff₀ hdiff, div_le_iff₀ hdiff]
      have h1 := (div_le_iff₀ hdenR).mp hu1
      constructor <;> nlinarith
    have hp := polyCheck_sound fuel _ _ h hv
    rw [peval_scaleAsc, peval_tshift] at hp
    cases bs with
    | nil =>
      simp [scaleDesc] at hp
      linarith [Nat.cast_nonneg (α := ℝ) (K * (2 * den).natAbs ^ 0)]
    | cons b bs' =>
      have hd2 : ((2 * den : ℤ) : ℝ) ≠ 0 := by push_cast; linarith
      have he : ((den - lo : ℤ) : ℝ) * v + ((den + lo : ℤ) : ℝ) = ((2 * den : ℤ) : ℝ) * u := by
        dsimp [v]; push_cast; field_simp; ring
      have hlen : (b :: bs').length - 1 = bs'.length := rfl
      rw [hlen, he, peval_scaleDesc_node (2 * den) hd2 (b :: bs') bs'.length u (by simp)] at hp
      have habs : (((2 * den).natAbs : ℕ) : ℝ) = ((2 * den : ℤ) : ℝ) := by
        rw [Nat.cast_natAbs, Int.cast_abs, abs_of_pos (by push_cast; linarith)]
      have hpos : (0 : ℝ) < ((2 * den : ℤ) : ℝ) ^ bs'.length := by positivity
      simp only [Int.cast_one, one_mul, Nat.cast_mul, Nat.cast_pow, habs] at hp
      nlinarith


theorem grid_cover_pos {Q j0 j1 : ℕ} (hQ : 0 < Q) (hj : j0 < j1) {f : ℝ → ℝ}
    (hall : ∀ j, j0 ≤ j → j < j1 → ∀ u : ℝ, |u| ≤ 1 → 0 < f ((j : ℝ) / Q + u / (2 * Q))) :
    ∀ y : ℝ, (2 * (j0 : ℝ) - 1) / (2 * Q) ≤ y → y ≤ (2 * (j1 : ℝ) - 1) / (2 * Q) → 0 < f y := by
  intro y hy1 hy2
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hlo : 2 * (j0 : ℝ) - 1 ≤ 2 * Q * y := by
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Q)).mp hy1; linarith
  have hhi : 2 * Q * y ≤ 2 * (j1 : ℝ) - 1 := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Q)).mp hy2; linarith
  rcases eq_or_lt_of_le hhi with heq | hlt
  · set j := j1 - 1
    have hjR : (j : ℝ) = (j1 : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    have := hall j (by omega) (by omega) 1 (by simp)
    rwa [show (j : ℝ) / Q + 1 / (2 * Q) = y by rw [hjR]; field_simp; linarith] at this
  · set q : ℤ := ⌊(Q : ℝ) * y + 1 / 2⌋
    have hq1 : (q : ℝ) ≤ (Q : ℝ) * y + 1 / 2 := Int.floor_le _
    have hq2 : (Q : ℝ) * y + 1 / 2 < (q : ℝ) + 1 := Int.lt_floor_add_one _
    have hqj0 : (j0 : ℤ) ≤ q := by
      apply Int.le_floor.mpr; push_cast; linarith
    have hqj1 : q < (j1 : ℤ) := by
      have : (q : ℝ) < (j1 : ℝ) := by linarith
      exact_mod_cast this
    set j : ℕ := q.toNat
    have hjq : (j : ℝ) = (q : ℝ) := by
      have : (j : ℤ) = q := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    set u : ℝ := 2 * Q * y - 2 * (j : ℝ)
    have hu : |u| ≤ 1 := by rw [abs_le]; dsimp [u]; constructor <;> linarith
    have := hall j (by omega) (by omega) u hu
    rwa [show (j : ℝ) / Q + u / (2 * Q) = y by dsimp [u]; field_simp; ring] at this

end SignUnc.Swar
