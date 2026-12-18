module


public import SignUnc.SwarChunkSound

@[expose] public section

namespace SignUnc.Swar

open Finset BigOperators Real Complex SignUnc SignUnc.Chk Ival.Ball


lemma two_div_sqrt_mem {a : ℝ} {n r P : ℕ} (ha : 0 < a)
    (hlo : ((n - r : ℤ) : ℝ) ^ 2 * a ≤ 4 * ((2 ^ P : ℕ) : ℝ) ^ 2)
    (hhi : 4 * ((2 ^ P : ℕ) : ℝ) ^ 2 ≤ ((n + r : ℕ) : ℝ) ^ 2 * a) (hrn : r ≤ n) :
    |(n : ℝ) / 2 ^ P - 2 / Real.sqrt a| ≤ (r : ℝ) / 2 ^ P := by
  have hP : (0 : ℝ) < 2 ^ P := by positivity
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hloR : ((n - r : ℤ) : ℝ) * Real.sqrt a ≤ 2 * 2 ^ P := by
    have hnn : 0 ≤ ((n - r : ℤ) : ℝ) * Real.sqrt a :=
      mul_nonneg (by (have : (r : ℝ) ≤ n := by exact_mod_cast hrn); push_cast; linarith) hsa.le
    have hsq : (((n - r : ℤ) : ℝ) * Real.sqrt a) ^ 2 ≤ (2 * (2 : ℝ) ^ P) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt ha.le]; push_cast at hlo ⊢; linarith
    nlinarith
  have hhiR : 2 * 2 ^ P ≤ ((n + r : ℕ) : ℝ) * Real.sqrt a := by
    have hnn : 0 ≤ ((n + r : ℕ) : ℝ) * Real.sqrt a := by positivity
    have hsq : (2 * (2 : ℝ) ^ P) ^ 2 ≤ (((n + r : ℕ) : ℝ) * Real.sqrt a) ^ 2 := by
      rw [mul_pow (((n + r : ℕ) : ℝ)), Real.sq_sqrt ha.le]; push_cast at hhi ⊢; linarith
    nlinarith
  have h1 : ((n : ℝ) - r) / 2 ^ P ≤ 2 / Real.sqrt a := by
    rw [div_le_div_iff₀ hP hsa]; push_cast at hloR; linarith
  have h2 : 2 / Real.sqrt a ≤ ((n : ℝ) + r) / 2 ^ P := by
    rw [div_le_div_iff₀ hsa hP]; push_cast at hhiR; linarith
  rw [abs_le]; constructor <;> linarith [show ((n : ℝ) - r) / 2 ^ P = (n : ℝ) / 2 ^ P - r / 2 ^ P by ring,
    show ((n : ℝ) + r) / 2 ^ P = (n : ℝ) / 2 ^ P + r / 2 ^ P by ring]

lemma laneInt_shiftLeft_16 {Xp Xm k : ℕ}
    (hp : ∀ j, lane 80 Xp j < 2 ^ 64) (hm : ∀ j, lane 80 Xm j < 2 ^ 64) :
    (laneInt 80 (Xp <<< 16) (Xm <<< 16) k : ℝ) / 2 ^ 64 = (laneInt 80 Xp Xm k : ℝ) / 2 ^ 48 := by
  have hsh : ∀ X, (∀ j, lane 80 X j < 2 ^ 64) → lane 80 (X <<< 16) k = lane 80 X k * 2 ^ 16 := by
    intro X hX
    apply Nat.eq_of_testBit_eq; intro b
    rw [← Nat.shiftLeft_eq]
    simp only [lane, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftLeft, testBit_laneMask]
    by_cases hb : b < 80
    · simp only [hb, decide_true, Bool.and_true]
      by_cases h16 : 16 ≤ b
      · have heq : k * 80 + b - 16 = k * 80 + (b - 16) := by omega
        simp [show 16 ≤ k * 80 + b by omega, h16, heq, show b - 16 < 80 by omega]
      · simp only [h16, decide_false, Bool.false_and]
        by_cases hk : k = 0
        · subst hk; simp [h16]
        · simp only [show 16 ≤ k * 80 + b by omega, decide_true, Bool.true_and]
          have hprev : k * 80 + b - 16 = (k - 1) * 80 + (b + 64) := by omega
          rw [hprev]
          have htb := Nat.testBit_lt_two_pow (x := lane 80 X (k - 1))
            (lt_of_lt_of_le (hX (k - 1)) (Nat.pow_le_pow_right (by omega) (show 64 ≤ b + 64 by omega)))
          simp only [lane, Nat.testBit_and, Nat.testBit_shiftRight, testBit_laneMask,
            show b + 64 < 80 by omega, decide_true, Bool.and_true] at htb
          exact htb
    · simp only [hb, decide_false, Bool.and_false, Bool.false_eq, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      right; by_cases h80 : b - 16 < 80
      · left
        have htb := Nat.testBit_lt_two_pow (x := lane 80 X k)
          (lt_of_lt_of_le (hX k) (Nat.pow_le_pow_right (by omega) (show 64 ≤ b - 16 by omega)))
        simp only [lane, Nat.testBit_and, Nat.testBit_shiftRight, testBit_laneMask, h80, decide_true, Bool.and_true] at htb
        exact htb
      · right; exact h80
  unfold laneInt; rw [hsh Xp hp, hsh Xm hm]; push_cast; ring

lemma signedDiff_of_abs {u v tol : Nat} (h : |(u : Int) - v| ≤ tol) :
    (if u ≤ v then decide (v - u ≤ tol) else decide (u - v ≤ tol)) = true := by
  split_ifs with huv
  · rw [decide_eq_true_eq]; rw [abs_le] at h; omega
  · rw [decide_eq_true_eq]; rw [abs_le] at h; omega

lemma checkMulStreamW_of_forall (Wa Wb Wz P tol : Nat) :
    ∀ n ap am bp bm zp zm,
      (∀ j < n, |laneInt Wa ap am j * laneInt Wb bp bm j - laneInt Wz zp zm j * (2 ^ P : Int)| ≤ tol) →
      checkMulStreamW Wa Wb Wz (laneMask Wa) (laneMask Wb) (laneMask Wz) P tol n ap am bp bm zp zm = true
  | 0, _, _, _, _, _, _, _ => rfl
  | n + 1, ap, am, bp, bm, zp, zm, h => by
    simp only [checkMulStreamW, Bool.and_eq_true]
    refine ⟨?_, checkMulStreamW_of_forall Wa Wb Wz P tol n _ _ _ _ _ _ fun j hj => by
      simpa only [laneInt, lane_shiftRight] using h (j + 1) (by omega)⟩
    unfold laneMulNear
    apply signedDiff_of_abs
    have h0 := h 0 (by omega)
    simp only [laneInt, lane, Nat.zero_mul, Nat.shiftRight_zero] at h0
    simp only [Nat.cast_add, Nat.cast_mul, Nat.shiftLeft_eq, Nat.cast_pow, Nat.cast_ofNat]
    convert h0 using 2; ring

lemma checkScaleConstW_of_forall (Wa Wz cp cm P tol : Nat) :
    ∀ n ap am zp zm,
      (∀ j < n, |laneInt Wa ap am j * ((cp : Int) - cm) - laneInt Wz zp zm j * (2 ^ P : Int)| ≤ tol) →
      checkScaleConstW Wa Wz (laneMask Wa) (laneMask Wz) cp cm P tol n ap am zp zm = true
  | 0, _, _, _, _, _ => rfl
  | n + 1, ap, am, zp, zm, h => by
    simp only [checkScaleConstW, Bool.and_eq_true]
    refine ⟨?_, checkScaleConstW_of_forall Wa Wz cp cm P tol n _ _ _ _ fun j hj => by
      simpa only [laneInt, lane_shiftRight] using h (j + 1) (by omega)⟩
    unfold laneMulNear; apply signedDiff_of_abs
    have h0 := h 0 (by omega)
    simp only [laneInt, lane, Nat.zero_mul, Nat.shiftRight_zero] at h0
    simp only [Nat.cast_add, Nat.cast_mul, Nat.shiftLeft_eq, Nat.cast_pow, Nat.cast_ofNat]
    convert h0 using 2; ring

lemma checkCMulStreamW_of_forall (Wa Wb Wz P tol : Nat) :
    ∀ n arp arm aip aim brp brm bip bim zrp zrm zip_ zim,
      (∀ j < n,
        |(laneInt Wa arp arm j * laneInt Wb brp brm j - laneInt Wa aip aim j * laneInt Wb bip bim j) -
          laneInt Wz zrp zrm j * (2 ^ P : Int)| ≤ tol ∧
        |(laneInt Wa arp arm j * laneInt Wb bip bim j + laneInt Wa aip aim j * laneInt Wb brp brm j) -
          laneInt Wz zip_ zim j * (2 ^ P : Int)| ≤ tol) →
      checkCMulStreamW Wa Wb Wz (laneMask Wa) (laneMask Wb) (laneMask Wz) P tol n
        arp arm aip aim brp brm bip bim zrp zrm zip_ zim = true
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _ => by simp [checkCMulStreamW]
  | n + 1, arp, arm, aip, aim, brp, brm, bip, bim, zrp, zrm, zip_, zim, h => by
    simp only [checkCMulStreamW, Bool.and_eq_true]
    refine ⟨⟨?_, ?_⟩, checkCMulStreamW_of_forall Wa Wb Wz P tol n _ _ _ _ _ _ _ _ _ _ _ _ fun j hj => by
      simpa only [laneInt, lane_shiftRight] using h (j + 1) (by omega)⟩
    · apply signedDiff_of_abs; have h0 := (h 0 (by omega)).1
      simp only [laneInt, lane, Nat.zero_mul, Nat.shiftRight_zero] at h0
      simp only [Nat.cast_add, Nat.cast_mul, Nat.shiftLeft_eq, Nat.cast_pow, Nat.cast_ofNat]
      convert h0 using 2; ring
    · apply signedDiff_of_abs; have h0 := (h 0 (by omega)).2
      simp only [laneInt, lane, Nat.zero_mul, Nat.shiftRight_zero] at h0
      simp only [Nat.cast_add, Nat.cast_mul, Nat.shiftLeft_eq, Nat.cast_pow, Nat.cast_ofNat]
      convert h0 using 2; ring

lemma checkCScaleConstW_of_forall (Wa Wz crp crm cip cim P tol : Nat) :
    ∀ n arp arm aip aim zrp zrm zip_ zim,
      (∀ j < n,
        |(laneInt Wa arp arm j * ((crp : Int) - crm) - laneInt Wa aip aim j * ((cip : Int) - cim)) -
          laneInt Wz zrp zrm j * (2 ^ P : Int)| ≤ tol ∧
        |(laneInt Wa arp arm j * ((cip : Int) - cim) + laneInt Wa aip aim j * ((crp : Int) - crm)) -
          laneInt Wz zip_ zim j * (2 ^ P : Int)| ≤ tol) →
      checkCScaleConstW Wa Wz (laneMask Wa) (laneMask Wz) crp crm cip cim P tol n
        arp arm aip aim zrp zrm zip_ zim = true
  | 0, _, _, _, _, _, _, _, _, _ => rfl
  | n + 1, arp, arm, aip, aim, zrp, zrm, zip_, zim, h => by
    simp only [checkCScaleConstW, Bool.and_eq_true]
    refine ⟨⟨?_, ?_⟩, checkCScaleConstW_of_forall Wa Wz crp crm cip cim P tol n _ _ _ _ _ _ _ _ fun j hj => by
      simpa only [laneInt, lane_shiftRight] using h (j + 1) (by omega)⟩
    · apply signedDiff_of_abs; have h0 := (h 0 (by omega)).1
      simp only [laneInt, lane, Nat.zero_mul, Nat.shiftRight_zero] at h0
      simp only [Nat.cast_add, Nat.cast_mul, Nat.shiftLeft_eq, Nat.cast_pow, Nat.cast_ofNat]
      convert h0 using 2; ring
    · apply signedDiff_of_abs; have h0 := (h 0 (by omega)).2
      simp only [laneInt, lane, Nat.zero_mul, Nat.shiftRight_zero] at h0
      simp only [Nat.cast_add, Nat.cast_mul, Nat.shiftLeft_eq, Nat.cast_pow, Nat.cast_ofNat]
      convert h0 using 2; ring

lemma checkEserStream_of_forall (W P p2 tol alStepP alStepM twoBeP twoBeM : Nat) :
    ∀ n (idx0 : Int) e0p e0m e1p e1m e2p e2m,
      (∀ j < n, |((idx0 + j) * ((alStepP : Int) - alStepM)) * laneInt W e1p e1m j +
          ((twoBeP : Int) - twoBeM) * laneInt W e0p e0m j -
          (p2 : Int) * laneInt W e2p e2m j * (2 ^ P : Int)| ≤ tol) →
      checkEserStream W (laneMask W) P p2 tol alStepP alStepM twoBeP twoBeM n idx0 e0p e0m e1p e1m e2p e2m = true
  | 0, _, _, _, _, _, _, _, _ => rfl
  | n + 1, idx0, e0p, e0m, e1p, e1m, e2p, e2m, h => by
    simp only [checkEserStream, Bool.and_eq_true]
    refine ⟨?_, checkEserStream_of_forall W P p2 tol alStepP alStepM twoBeP twoBeM n (idx0 + 1) _ _ _ _ _ _ fun j hj => by
      have hs := h (j + 1) (by omega)
      simp only [laneInt, lane_shiftRight] at hs ⊢
      convert hs using 4; push_cast; ring⟩
    have h0 := h 0 (by omega)
    simp only [laneInt, lane, Nat.zero_mul, Nat.shiftRight_zero, Nat.cast_zero, add_zero] at h0
    by_cases hidx : 0 ≤ idx0
    · simp only [hidx, ↓reduceIte]; apply signedDiff_of_abs
      have hk : ((idx0.natAbs : Nat) : Int) = idx0 := Int.natAbs_of_nonneg hidx
      simp only [Nat.cast_add, Nat.cast_mul, Nat.shiftLeft_eq, Nat.cast_pow, Nat.cast_ofNat, hk]
      convert h0 using 2; ring
    · simp only [hidx, ↓reduceIte]; apply signedDiff_of_abs
      have hk : ((idx0.natAbs : Nat) : Int) = -idx0 := Int.ofNat_natAbs_of_nonpos (by omega)
      simp only [Nat.cast_add, Nat.cast_mul, Nat.shiftLeft_eq, Nat.cast_pow, Nat.cast_ofNat, hk]
      convert h0 using 2; ring


theorem mul_idx_scale_sound {W P p1 tol alStepP alStepM n : ℕ} {idx0 : ℤ}
    {up um vp vm : ℕ} {alStep δu δal Mu : ℝ} {u : ℕ → ℝ}
    (hp1 : 0 < p1)
    (hchk : checkEserStream W (laneMask W) P p1 tol alStepP alStepM 0 0 n idx0 0 0 up um vp vm = true)
    (hal : |(((alStepP : ℤ) - alStepM : ℤ) : ℝ) / 2 ^ P - alStep| ≤ δal)
    (hu : ∀ j < n, |(laneInt W up um j : ℝ) / 2 ^ P - u j| ≤ δu)
    (hMu : ∀ j < n, |u j| ≤ Mu)
    (_hδu : 0 ≤ δu) (hδal : 0 ≤ δal) :
    ∀ j < n,
      |(laneInt W vp vm j : ℝ) / 2 ^ P - ((idx0 + j : ℤ) : ℝ) * alStep * u j / (p1 : ℝ)| ≤
        (|((idx0 + j : ℤ) : ℝ)| * (|(((alStepP : ℤ) - alStepM : ℤ) : ℝ) / 2 ^ P| * δu + δal * Mu) +
          (tol : ℝ) / 2 ^ (2 * P)) / (p1 : ℝ) := by
  have hs := checkEserStream_sound W P p1 tol alStepP alStepM 0 0 n idx0 0 0 up um vp vm hchk
  have hP2 : (0 : ℝ) < 2 ^ (2 * P) := by positivity
  have hpR : (0 : ℝ) < p1 := by exact_mod_cast hp1
  intro j hj
  set s : ℝ := ((idx0 + j : ℤ) : ℝ)
  set al' : ℝ := (((alStepP : ℤ) - alStepM : ℤ) : ℝ) / 2 ^ P
  set u' : ℝ := (laneInt W up um j : ℝ) / 2 ^ P
  set v' : ℝ := (laneInt W vp vm j : ℝ) / 2 ^ P
  have hr := hs j hj
  simp only [laneInt, lane_zero, Nat.cast_zero, sub_self, mul_zero, add_zero] at hr
  have hRR : |s * (((alStepP : ℤ) - alStepM : ℤ) : ℝ) * (laneInt W up um j : ℝ) -
      (p1 : ℝ) * (laneInt W vp vm j : ℝ) * 2 ^ P| ≤ tol := by
    have := abs_int_cast_le hr; dsimp [s] at *; unfold laneInt at this ⊢; push_cast at this ⊢; exact this
  have hpow : (2 : ℝ) ^ (2 * P) = ((2 : ℝ) ^ P) ^ 2 := by rw [← pow_mul, mul_comm]
  have hstep : |s * al' * u' - (p1 : ℝ) * v'| ≤ (tol : ℝ) / 2 ^ (2 * P) := by
    have heq : s * al' * u' - (p1 : ℝ) * v' =
        (s * (((alStepP : ℤ) - alStepM : ℤ) : ℝ) * (laneInt W up um j : ℝ) -
          (p1 : ℝ) * (laneInt W vp vm j : ℝ) * 2 ^ P) / 2 ^ (2 * P) := by
      dsimp [al', u', v']; rw [hpow]; field_simp
    rw [heq, abs_div, abs_of_pos hP2]; exact div_le_div_of_nonneg_right hRR hP2.le
  have hdiff : (p1 : ℝ) * (v' - s * alStep * u j / (p1 : ℝ)) =
      -(s * al' * u' - (p1 : ℝ) * v') + s * (al' * (u' - u j) + (al' - alStep) * u j) := by
    field_simp; ring
  have hb : |(p1 : ℝ) * (v' - s * alStep * u j / (p1 : ℝ))| ≤
      |s| * (|al'| * δu + δal * Mu) + (tol : ℝ) / 2 ^ (2 * P) := by
    rw [hdiff]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_mul]
    have t2 : |al' * (u' - u j) + (al' - alStep) * u j| ≤ |al'| * δu + δal * Mu := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (hu j hj) (abs_nonneg _))
        (mul_le_mul hal (hMu j hj) (abs_nonneg _) hδal)
    linarith [mul_le_mul_of_nonneg_left t2 (abs_nonneg s)]
  rw [abs_mul, abs_of_pos hpR] at hb
  exact (le_div_iff₀ hpR).mpr (by linarith)


lemma norm_rotChirp_0 {W P crp crm cip cim j : ℕ} {z : ℂ} {δ : ℝ}
    (h : ‖laneC W P crp crm cip cim j - z‖ ≤ δ) :
    ‖laneC W P crp crm cip cim j - I ^ 0 * z‖ ≤ δ := by simpa using h

lemma norm_rotChirp_1 {W P crp crm cip cim j : ℕ} {z : ℂ} {δ : ℝ}
    (h : ‖laneC W P crp crm cip cim j - z‖ ≤ δ) :
    ‖laneC W P cim cip crp crm j - I ^ 1 * z‖ ≤ δ := by
  have heq : laneC W P cim cip crp crm j - I ^ 1 * z = I * (laneC W P crp crm cip cim j - z) := by
    apply Complex.ext <;> simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, pow_one, laneC_re, laneC_im, laneInt, Int.cast_sub, Int.cast_natCast] <;> ring
  rw [heq, norm_mul, Complex.norm_I, one_mul]; exact h

lemma norm_rotChirp_2 {W P crp crm cip cim j : ℕ} {z : ℂ} {δ : ℝ}
    (h : ‖laneC W P crp crm cip cim j - z‖ ≤ δ) :
    ‖laneC W P crm crp cim cip j - I ^ 2 * z‖ ≤ δ := by
  have heq : laneC W P crm crp cim cip j - I ^ 2 * z = -(laneC W P crp crm cip cim j - z) := by
    apply Complex.ext <;> simp only [Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
      Complex.I_sq, neg_mul, one_mul, laneC_re, laneC_im, laneInt, Int.cast_sub, Int.cast_natCast] <;> ring
  rw [heq, norm_neg]; exact h

lemma norm_rotChirp_3 {W P crp crm cip cim j : ℕ} {z : ℂ} {δ : ℝ}
    (h : ‖laneC W P crp crm cip cim j - z‖ ≤ δ) :
    ‖laneC W P cip cim crm crp j - I ^ 3 * z‖ ≤ δ := by
  have heq : laneC W P cip cim crm crp j - I ^ 3 * z = (-I) * (laneC W P crp crm cip cim j - z) := by
    have hi3 : I ^ 3 = -I := by rw [pow_succ, Complex.I_sq]; ring
    rw [hi3]; apply Complex.ext <;> simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, laneC_re, laneC_im, laneInt, Int.cast_sub, Int.cast_natCast] <;> ring
  rw [heq, norm_mul, norm_neg, Complex.norm_I, one_mul]; exact h

lemma rotChirp_mod4 (p : ℕ) : I ^ p = I ^ (p % 4) := Ival.Ball.I_pow_mod4 p

theorem mul_real_chirp_sound {W P n tol : ℕ} {up um crp crm cip cim arp arm aip aim : ℕ}
    {uExact : ℕ → ℝ} {cExact : ℕ → ℂ} {δu δc Mu : ℝ}
    (hr_chk : checkMulStreamW W W W (laneMask W) (laneMask W) (laneMask W) P tol n up um crp crm arp arm = true)
    (hi_chk : checkMulStreamW W W W (laneMask W) (laneMask W) (laneMask W) P tol n up um cip cim aip aim = true)
    (hu : ∀ k < n, |(laneInt W up um k : ℝ) / 2 ^ P - uExact k| ≤ δu)
    (hMu : ∀ k < n, |uExact k| ≤ Mu)
    (hc : ∀ k < n, ‖laneC W P crp crm cip cim k - cExact k‖ ≤ δc)
    (hcN : ∀ k < n, ‖cExact k‖ ≤ 1) (hδu : 0 ≤ δu) (_hδc : 0 ≤ δc) :
    ∀ k < n,
      ‖laneC W P arp arm aip aim k - ((uExact k : ℂ) * cExact k)‖ ≤
        δu * (1 + δc) + Mu * δc + 2 * (tol : ℝ) / 2 ^ (2 * P) := by
  have hhr := checkMulStreamW_sound W W W P tol n _ _ _ _ _ _ hr_chk
  have hhi := checkMulStreamW_sound W W W P tol n _ _ _ _ _ _ hi_chk
  intro k hk
  set u' : ℂ := (((laneInt W up um k : ℝ) / 2 ^ P : ℝ) : ℂ)
  set c' : ℂ := laneC W P crp crm cip cim k
  have hprod : ‖laneC W P arp arm aip aim k - u' * c'‖ ≤ 2 * (tol : ℝ) / 2 ^ (2 * P) := by
    have h1 := norm_laneC_sub_mul (W := W) (P := P) (rp := arp) (rm := arm) (ip := aip) (im := aim) (j := k)
      (ar := laneInt W up um k) (ai := 0) (br := laneInt W crp crm k) (bi := laneInt W cip cim k)
      (by simpa using hhr k hk) (by simpa using hhi k hk)
    simpa [u', c', laneC] using h1
  have hc'_le : ‖c'‖ ≤ 1 + δc := by
    calc ‖c'‖ = ‖(c' - cExact k) + cExact k‖ := by ring_nf
      _ ≤ ‖c' - cExact k‖ + ‖cExact k‖ := norm_add_le _ _
      _ ≤ δc + 1 := add_le_add (hc k hk) (hcN k hk)
      _ = 1 + δc := add_comm _ _
  have hu'_err : ‖u' - (uExact k : ℂ)‖ ≤ δu := by
    dsimp [u']; rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact hu k hk
  have huc : ‖u' * c' - (uExact k : ℂ) * cExact k‖ ≤ δu * (1 + δc) + Mu * δc := by
    rw [show u' * c' - (uExact k : ℂ) * cExact k = (u' - uExact k) * c' + (uExact k : ℂ) * (c' - cExact k) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact add_le_add (mul_le_mul hu'_err hc'_le (norm_nonneg _) hδu)
      (mul_le_mul (hMu k hk) (hc k hk) (norm_nonneg _) ((abs_nonneg _).trans (hMu k hk)))
  calc ‖laneC W P arp arm aip aim k - (uExact k : ℂ) * cExact k‖
      = ‖(laneC W P arp arm aip aim k - u' * c') + (u' * c' - (uExact k : ℂ) * cExact k)‖ := by ring_nf
    _ ≤ ‖laneC W P arp arm aip aim k - u' * c'‖ + ‖u' * c' - (uExact k : ℂ) * cExact k‖ := norm_add_le _ _
    _ ≤ _ := by linarith

theorem bluestein_cert_sound {K M shift lenOut B tol cs chunks p : ℕ}
    {arp arm aip aim crp crm cip cim brp brm bip bim Tp Tm : ℕ}
    {uExact : ℕ → ℝ} {δa δc L1 : ℝ}
    (hK : 0 < K) (hM : 0 < M) (hsh : shift + 1 = K) (hlo : 1 ≤ lenOut)
    (hK20 : K ≤ 2 ^ 20) (hlo20 : lenOut - 1 ≤ 2 ^ 20)
    (hfit : 4 * (K * (2 ^ B * 2 ^ B)) < 2 ^ 160)
    (harp : ∀ k < K, lane 80 arp k < 2 ^ B) (harm : ∀ k < K, lane 80 arm k < 2 ^ B)
    (haip : ∀ k < K, lane 80 aip k < 2 ^ B) (haim : ∀ k < K, lane 80 aim k < 2 ^ B)
    (hcrp : ∀ d ≤ max shift (lenOut - 1), lane 80 crp d < 2 ^ B) (hcrm : ∀ d ≤ max shift (lenOut - 1), lane 80 crm d < 2 ^ B)
    (hcip : ∀ d ≤ max shift (lenOut - 1), lane 80 cip d < 2 ^ B) (hcim : ∀ d ≤ max shift (lenOut - 1), lane 80 cim d < 2 ^ B)
    (ha : ∀ k < K, ‖laneC 80 64 arp arm aip aim k - (uExact k : ℂ) * Complex.exp (π * I * ((k : ℂ) ^ 2) / M)‖ ≤ δa)
    (hL1 : ∑ k ∈ range K, |uExact k| ≤ L1)
    (hc : ∀ d ≤ max shift (lenOut - 1), ‖laneC 80 64 crp crm cip cim d - Complex.exp (π * I * ((d : ℂ) ^ 2) / M)‖ ≤ δc)
    (hb : ∀ j < lenOut, ‖laneC 80 64 brp brm bip bim j - I ^ p * Complex.exp (π * I * ((j : ℂ) ^ 2) / M)‖ ≤ δc)
    (hδa : 0 ≤ δa) (hδc : 0 ≤ δc)
    (hchk :
      let uRp := widenTree 80 160 K arp; let uRm := widenTree 80 160 K arm
      let uIp := widenTree 80 160 K aip; let uIm := widenTree 80 160 K aim
      let kRp := chirpKerFast 80 160 shift lenOut crp; let kRm := chirpKerFast 80 160 shift lenOut crm
      let kIp := chirpKerFast 80 160 shift lenOut cim; let kIm := chirpKerFast 80 160 shift lenOut cip
      let zRp := (uRp * kRp + uRm * kRm + uIp * kIm + uIm * kIp) >>> (shift * 160)
      let zRm := (uRp * kRm + uRm * kRp + uIp * kIp + uIm * kIm) >>> (shift * 160)
      let zIp := (uRp * kIp + uRm * kIm + uIp * kRp + uIm * kRm) >>> (shift * 160)
      let zIm := (uRp * kIm + uRm * kIp + uIp * kRm + uIm * kRp) >>> (shift * 160)
      checkReCMulChk cs 160 80 80 (laneMask 160) (laneMask 80) (laneMask 80) 128 tol chunks 0 lenOut
        zRp zRm zIp zIm brp brm bip bim Tp Tm = true) :
    ∀ j < lenOut,
      |(laneInt 80 Tp Tm j : ℝ) / 2 ^ 64 -
        (∑ k ∈ range K, I ^ p * (uExact k : ℂ) * Complex.exp (2 * π * I * (k : ℂ) * (j : ℂ) / M)).re| ≤
      ((K : ℝ) * δa + (L1 + (K : ℝ) * δa) * δc) * (1 + δc) + L1 * δc + (tol : ℝ) / 2 ^ 192 := by
  dsimp only at hchk
  have hM0 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  obtain ⟨uRp_lt, uRp_l⟩ := widenTreeAux_spec 80 160 (by omega) 20 K arp hK20
  obtain ⟨uRm_lt, uRm_l⟩ := widenTreeAux_spec 80 160 (by omega) 20 K arm hK20
  obtain ⟨uIp_lt, uIp_l⟩ := widenTreeAux_spec 80 160 (by omega) 20 K aip hK20
  obtain ⟨uIm_lt, uIm_l⟩ := widenTreeAux_spec 80 160 (by omega) 20 K aim hK20
  obtain ⟨kRp_lt, kRp_l⟩ := chirpKerFast_spec (Ws := 80) (Wc := 160) (shift := shift) (lenOut := lenOut) (x := crp) (by omega) hlo (by omega) hlo20
  obtain ⟨kRm_lt, kRm_l⟩ := chirpKerFast_spec (Ws := 80) (Wc := 160) (shift := shift) (lenOut := lenOut) (x := crm) (by omega) hlo (by omega) hlo20
  obtain ⟨kIp_lt, kIp_l⟩ := chirpKerFast_spec (Ws := 80) (Wc := 160) (shift := shift) (lenOut := lenOut) (x := cim) (by omega) hlo (by omega) hlo20
  obtain ⟨kIm_lt, kIm_l⟩ := chirpKerFast_spec (Ws := 80) (Wc := 160) (shift := shift) (lenOut := lenOut) (x := cip) (by omega) hlo (by omega) hlo20
  have hcs := checkReCMulChk_sound cs 160 80 80 128 tol chunks 0 lenOut _ _ _ _ _ _ _ _ Tp Tm hchk
  intro j hj
  have hcre := complex_mul_conv_re (Wc := 160) (B := B) (nA := K) (nB := shift + lenOut) (shift := shift)
    (by omega) uRp_lt (fun k hk => by rw [uRp_l k hk]; exact harp k hk)
    uRm_lt (fun k hk => by rw [uRm_l k hk]; exact harm k hk)
    uIp_lt (fun k hk => by rw [uIp_l k hk]; exact haip k hk)
    uIm_lt (fun k hk => by rw [uIm_l k hk]; exact haim k hk)
    kRp_lt (fun m hm => by rw [kRp_l m hm]; exact hcrp _ (by omega))
    kRm_lt (fun m hm => by rw [kRm_l m hm]; exact hcrm _ (by omega))
    kIp_lt (fun m hm => by rw [kIp_l m hm]; exact hcim _ (by omega))
    kIm_lt (fun m hm => by rw [kIm_l m hm]; exact hcip _ (by omega)) hfit j
  have hcim_eq := complex_mul_conv_im (Wc := 160) (B := B) (nA := K) (nB := shift + lenOut) (shift := shift)
    (by omega) uRp_lt (fun k hk => by rw [uRp_l k hk]; exact harp k hk)
    uRm_lt (fun k hk => by rw [uRm_l k hk]; exact harm k hk)
    uIp_lt (fun k hk => by rw [uIp_l k hk]; exact haip k hk)
    uIm_lt (fun k hk => by rw [uIm_l k hk]; exact haim k hk)
    kRp_lt (fun m hm => by rw [kRp_l m hm]; exact hcrp _ (by omega))
    kRm_lt (fun m hm => by rw [kRm_l m hm]; exact hcrm _ (by omega))
    kIp_lt (fun m hm => by rw [kIp_l m hm]; exact hcim _ (by omega))
    kIm_lt (fun m hm => by rw [kIm_l m hm]; exact hcip _ (by omega)) hfit j
  let a' : ℕ → ℂ := fun k => laneC 80 64 arp arm aip aim k
  let a : ℕ → ℂ := fun k => (uExact k : ℂ) * Complex.exp (π * I * ((k : ℂ) ^ 2) / M)
  let cker' : ℕ → ℂ := fun d => laneC 80 64 crp crm cim cip d
  let cker : ℕ → ℂ := fun d => Complex.exp (-(π * I * ((d : ℂ) ^ 2) / M))
  let Z' : ℂ := ∑ k ∈ range K, a' k * cker' (((j : Int) - k).natAbs)
  let Z : ℂ := ∑ k ∈ range K, a k * Complex.exp (-(π * I * (((j : ℂ) - (k : ℂ)) ^ 2) / M))
  let zRp := (widenTree 80 160 K arp * chirpKerFast 80 160 shift lenOut crp +
    widenTree 80 160 K arm * chirpKerFast 80 160 shift lenOut crm +
    widenTree 80 160 K aip * chirpKerFast 80 160 shift lenOut cip +
    widenTree 80 160 K aim * chirpKerFast 80 160 shift lenOut cim) >>> (shift * 160)
  let zRm := (widenTree 80 160 K arp * chirpKerFast 80 160 shift lenOut crm +
    widenTree 80 160 K arm * chirpKerFast 80 160 shift lenOut crp +
    widenTree 80 160 K aip * chirpKerFast 80 160 shift lenOut cim +
    widenTree 80 160 K aim * chirpKerFast 80 160 shift lenOut cip) >>> (shift * 160)
  let zIp := (widenTree 80 160 K arp * chirpKerFast 80 160 shift lenOut cim +
    widenTree 80 160 K arm * chirpKerFast 80 160 shift lenOut cip +
    widenTree 80 160 K aip * chirpKerFast 80 160 shift lenOut crp +
    widenTree 80 160 K aim * chirpKerFast 80 160 shift lenOut crm) >>> (shift * 160)
  let zIm := (widenTree 80 160 K arp * chirpKerFast 80 160 shift lenOut cip +
    widenTree 80 160 K arm * chirpKerFast 80 160 shift lenOut cim +
    widenTree 80 160 K aip * chirpKerFast 80 160 shift lenOut crm +
    widenTree 80 160 K aim * chirpKerFast 80 160 shift lenOut crp) >>> (shift * 160)
  have hZ'_re : (laneInt 160 zRp zRm j : ℝ) / 2 ^ 128 = Z'.re := by
    dsimp only [zRp, zRm, widenTree]
    rw [hcre]; push_cast; simp only [Z', Complex.re_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k < K := Finset.mem_range.mp hk
    rw [Finset.sum_eq_single (shift + j - k)]
    · have hkm : k + (shift + j - k) = shift + j := by omega
      have hml : shift + j - k < shift + lenOut := by omega
      have hd : (((shift + j - k : ℕ) : Int) - shift).natAbs = ((j : Int) - k).natAbs := by omega
      simp only [hkm, ↓reduceIte, a', cker', Complex.mul_re, laneC_re, laneC_im, laneInt,
        uRp_l k hk', uRm_l k hk', uIp_l k hk', uIm_l k hk',
        kRp_l _ hml, kRm_l _ hml, kIp_l _ hml, kIm_l _ hml, hd]
      push_cast; ring
    · intro m _ hne; simp [show ¬ k + m = shift + j by omega]
    · intro hc'; exact absurd (Finset.mem_range.mpr (by omega)) hc'
  have hZ'_im : (laneInt 160 zIp zIm j : ℝ) / 2 ^ 128 = Z'.im := by
    dsimp only [zIp, zIm, widenTree]
    rw [hcim_eq]; push_cast; simp only [Z', Complex.im_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k < K := Finset.mem_range.mp hk
    rw [Finset.sum_eq_single (shift + j - k)]
    · have hkm : k + (shift + j - k) = shift + j := by omega
      have hml : shift + j - k < shift + lenOut := by omega
      have hd : (((shift + j - k : ℕ) : Int) - shift).natAbs = ((j : Int) - k).natAbs := by omega
      simp only [hkm, ↓reduceIte, a', cker', Complex.mul_im, laneC_re, laneC_im, laneInt,
        uRp_l k hk', uRm_l k hk', uIp_l k hk', uIm_l k hk',
        kRp_l _ hml, kRm_l _ hml, kIp_l _ hml, kIm_l _ hml, hd]
      push_cast; ring
    · intro m _ hne; simp [show ¬ k + m = shift + j by omega]
    · intro hc'; exact absurd (Finset.mem_range.mpr (by omega)) hc'
  have hnorm_e : ∀ θ : ℝ, ‖Complex.exp ((θ : ℂ) * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I
  have hcker_err : ∀ d ≤ max shift (lenOut - 1), ‖cker' d - cker d‖ ≤ δc := by
    intro d hd
    have hconj : cker' d - cker d = starRingEnd ℂ (laneC 80 64 crp crm cip cim d - Complex.exp (π * I * ((d : ℂ) ^ 2) / M)) := by
      rw [map_sub, ← Complex.exp_conj]
      congr 1
      · apply Complex.ext <;> simp only [cker', Complex.conj_re, Complex.conj_im,
          laneC_re, laneC_im, laneInt, Int.cast_sub, Int.cast_natCast]; ring
      · simp [cker, Complex.conj_ofReal, div_eq_mul_inv]
    rw [hconj, Complex.norm_conj]; exact hc d hd
  have hZ_err : ‖Z' - Z‖ ≤ (K : ℝ) * δa + (L1 + (K : ℝ) * δa) * δc := by
    rw [show Z' - Z = ∑ k ∈ range K, ((a' k - a k) * Complex.exp (-(π * I * (((j : ℂ) - k) ^ 2) / M)) +
        a' k * (cker' (((j : Int) - k).natAbs) - cker (((j : Int) - k).natAbs))) by
      simp only [Z', Z, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hsq : ((((j : Int) - k).natAbs : ℕ) : ℂ) ^ 2 = ((j : ℂ) - k) ^ 2 := by
        rw [← Int.cast_natCast (R := ℂ), ← Int.cast_pow, Int.natAbs_sq]; push_cast; rfl
      simp only [cker, hsq]; ring]
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ k ∈ range K, (δa + (|uExact k| + δa) * δc) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk' : k < K := Finset.mem_range.mp hk
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul,
              show -(π * I * (((j : ℂ) - k) ^ 2) / M) = ((-(π * ((j : ℝ) - k) ^ 2 / M) : ℝ) : ℂ) * I by push_cast; ring,
              hnorm_e, mul_one]
          have ha'_le : ‖a' k‖ ≤ |uExact k| + δa := by
            have haN : ‖a k‖ = |uExact k| := by
              simp only [a, norm_mul, Complex.norm_real, Real.norm_eq_abs,
                show π * I * ((k : ℂ) ^ 2) / M = (((π * ((k : ℝ) ^ 2) / M : ℝ) : ℂ)) * I by push_cast; ring,
                hnorm_e, mul_one]
            calc ‖a' k‖ = ‖(a' k - a k) + a k‖ := by ring_nf
              _ ≤ ‖a' k - a k‖ + ‖a k‖ := norm_add_le _ _
              _ ≤ δa + |uExact k| := add_le_add (ha k hk') haN.le
              _ = |uExact k| + δa := add_comm _ _
          exact add_le_add (ha k hk') (mul_le_mul ha'_le (hcker_err _ (by omega)) (norm_nonneg _) (by positivity))
      _ = (K : ℝ) * δa + ((∑ k ∈ range K, |uExact k|) + (K : ℝ) * δa) * δc := by
          simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ _ := by gcongr
  have hZ_norm : ‖Z‖ ≤ L1 := by
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ k ∈ range K, |uExact k| := by
          refine Finset.sum_le_sum fun k _ => ?_
          simp only [a, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            show π * I * ((k : ℂ) ^ 2) / M = (((π * ((k : ℝ) ^ 2) / M : ℝ) : ℂ)) * I by push_cast; ring,
            show -(π * I * (((j : ℂ) - k) ^ 2) / M) = ((-(π * ((j : ℝ) - k) ^ 2 / M) : ℝ) : ℂ) * I by push_cast; ring,
            hnorm_e, mul_one]; rfl
      _ ≤ L1 := hL1
  set B' : ℂ := laneC 80 64 brp brm bip bim j
  set B_ : ℂ := I ^ p * Complex.exp (π * I * ((j : ℂ) ^ 2) / M)
  have hB'_norm : ‖B'‖ ≤ 1 + δc := by
    have hBN : ‖B_‖ = 1 := by
      simp only [B_, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul,
        show π * I * ((j : ℂ) ^ 2) / M = (((π * ((j : ℝ) ^ 2) / M : ℝ) : ℂ)) * I by push_cast; ring, hnorm_e]
    calc ‖B'‖ = ‖(B' - B_) + B_‖ := by ring_nf
      _ ≤ ‖B' - B_‖ + ‖B_‖ := norm_add_le _ _
      _ ≤ δc + 1 := add_le_add (hb j hj) hBN.le
      _ = 1 + δc := add_comm _ _
  have hsum_eq : ∑ k ∈ range K, I ^ p * (uExact k : ℂ) * Complex.exp (2 * π * I * (k : ℂ) * (j : ℂ) / M) = B_ * Z := by
    have := bluestein_sum (K := K) hM0 (fun k => I ^ p * (uExact k : ℂ)) j
    rw [this]; simp only [B_, Z, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by dsimp [a]; ring
  have hre_rnd : |(laneInt 80 Tp Tm j : ℝ) / 2 ^ 64 - (Z' * B').re| ≤ (tol : ℝ) / 2 ^ 192 := by
    have hr := hcs j (by omega) (by omega)
    have hRR := abs_int_cast_le hr; push_cast at hRR
    have heq : (laneInt 80 Tp Tm j : ℝ) / 2 ^ 64 - (Z' * B').re =
        -((laneInt 160 zRp zRm j : ℝ) * (laneInt 80 brp brm j : ℝ) -
          (laneInt 160 zIp zIm j : ℝ) * (laneInt 80 bip bim j : ℝ) -
          (laneInt 80 Tp Tm j : ℝ) * 2 ^ 128) / 2 ^ 192 := by
      rw [Complex.mul_re, ← hZ'_re, ← hZ'_im, show B'.re = (laneInt 80 brp brm j : ℝ) / 2 ^ 64 from laneC_re ..,
          show B'.im = (laneInt 80 bip bim j : ℝ) / 2 ^ 64 from laneC_im ..]
      ring
    rw [show (340282366920938463463374607431768211456 : ℝ) = (2 : ℝ) ^ 128 by norm_num] at hRR
    rw [heq, abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 192)]
    exact div_le_div_of_nonneg_right (by exact hRR) (by positivity)
  have hre_diff : |(Z' * B').re - (B_ * Z).re| ≤ ‖Z' - Z‖ * (1 + δc) + L1 * δc := by
    rw [← Complex.sub_re, show Z' * B' - B_ * Z = (Z' - Z) * B' + Z * (B' - B_) by ring]
    refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans ?_)
    rw [norm_mul, norm_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hB'_norm (norm_nonneg _))
      (mul_le_mul hZ_norm (hb j hj) (norm_nonneg _) ((norm_nonneg _).trans hZ_norm))
  rw [hsum_eq]
  have h1 : |(laneInt 80 Tp Tm j : ℝ) / 2 ^ 64 - (B_ * Z).re| ≤
      |(laneInt 80 Tp Tm j : ℝ) / 2 ^ 64 - (Z' * B').re| + |(Z' * B').re - (B_ * Z).re| := by
    rw [show (laneInt 80 Tp Tm j : ℝ) / 2 ^ 64 - (B_ * Z).re =
        ((laneInt 80 Tp Tm j : ℝ) / 2 ^ 64 - (Z' * B').re) + ((Z' * B').re - (B_ * Z).re) by ring]
    exact abs_add_le _ _
  nlinarith


theorem group_fourier_taylor {G : SGroup} {Q M mT : ℕ} {η L1 smax : ℝ}
    {Tp Tm : ℕ → ℕ} {δT : ℕ → ℝ}
    (hk0 : G.k0 = 0) (hQ : 0 < Q) (hM : M = G.sd * Q) (hsd : 0 < G.sd) (hη : 0 ≤ η) (hsmax : 0 ≤ smax)
    (hL1 : ∑ k ∈ range G.len, |G.cR k| ≤ L1)
    (hsm : ∀ k < G.len, G.sR k ≤ smax)
    (j : ℕ)
    (hT : ∀ p ≤ mT,
      |(laneInt 80 (Tp p) (Tm p) (j % M) : ℝ) / 2 ^ 64 -
        (∑ k ∈ range G.len, I ^ p * (((G.cR k * (2 * π * G.sR k * η) ^ p / p.factorial : ℝ)) : ℂ) *
          Complex.exp (2 * π * I * (k : ℂ) * ((j % M : ℕ) : ℂ) / M)).re| ≤ δT p)
    {u : ℝ} (hu : |u| ≤ 1) :
    |∑ k ∈ range G.len, G.cR k * Real.cos (2 * π * G.sR k * ((j : ℝ) / Q + η * u)) -
      ∑ p ∈ range (mT + 1), (laneInt 80 (Tp p) (Tm p) (j % M) : ℝ) / 2 ^ 64 * u ^ p| ≤
    (∑ p ∈ range (mT + 1), δT p) + L1 * (2 * π * smax * η) ^ (mT + 1) / (mT + 1).factorial := by
  let exactT : ℕ → ℝ := fun p =>
    (∑ k ∈ range G.len, I ^ p * (((G.cR k * (2 * π * G.sR k * η) ^ p / p.factorial : ℝ)) : ℂ) *
      Complex.exp (2 * π * I * (k : ℂ) * ((j % M : ℕ) : ℂ) / M)).re
  have hQ0 : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hsd0 : (G.sd : ℂ) ≠ 0 := by exact_mod_cast hsd.ne'
  have hex_eq : ∑ p ∈ range (mT + 1), exactT p * u ^ p =
      ∑ k ∈ range G.len, G.cR k * ∑ p ∈ range (mT + 1),
        (((I * ((2 * π * G.sR k * η : ℝ) : ℂ)) ^ p / (p.factorial : ℂ)) *
          Complex.exp (2 * π * I * (G.sR k : ℂ) * (((j : ℝ) / Q : ℝ) : ℂ))).re * u ^ p := by
    simp only [exactT, Complex.re_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun p _ => ?_
    have hs : G.sR k = (k : ℝ) / G.sd := by simp [SGroup.sR, hk0]
    have hper := cexp_mod_period hM hQ0 hsd0 k j
    rw [show (G.sR k : ℂ) = (k : ℂ) / G.sd by rw [hs]; push_cast; rfl,
        show (((j : ℝ) / Q : ℝ) : ℂ) = (j : ℂ) / Q by push_cast; rfl, hper]
    have hre_eq : (I ^ p * ((G.cR k * (2 * π * ((k : ℝ) / G.sd) * η) ^ p / p.factorial : ℝ) : ℂ) *
          Complex.exp (2 * π * I * (k : ℂ) * ((j % M : ℕ) : ℂ) / M)).re =
        G.cR k * (((I * ((2 * π * ((k : ℝ) / G.sd) * η : ℝ) : ℂ)) ^ p / (p.factorial : ℂ)) *
          Complex.exp (2 * π * I * (k : ℂ) * ((j % M : ℕ) : ℂ) / M)).re := by
      rw [← Complex.re_ofReal_mul]; congr 1; push_cast; rw [mul_pow]; ring
    rw [hs] at *
    rw [hre_eq]; ring
  have h1 : |∑ k ∈ range G.len, G.cR k * Real.cos (2 * π * G.sR k * ((j : ℝ) / Q + η * u)) -
      ∑ p ∈ range (mT + 1), exactT p * u ^ p| ≤ L1 * (2 * π * smax * η) ^ (mT + 1) / (mT + 1).factorial := by
    rw [hex_eq, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ k ∈ range G.len, |G.cR k| * ((2 * π * smax * η) ^ (mT + 1) / (mT + 1).factorial) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [← mul_sub, abs_mul]
          refine mul_le_mul_of_nonneg_left ((cos_taylor_err hη mT hu).trans ?_) (abs_nonneg _)
          gcongr
          have hs0 : 0 ≤ G.sR k := by unfold SGroup.sR; positivity
          rw [abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hsm k (Finset.mem_range.mp hk)) (by positivity)) hη
      _ = (∑ k ∈ range G.len, |G.cR k|) * ((2 * π * smax * η) ^ (mT + 1) / (mT + 1).factorial) := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right hL1 (by positivity)
  have h2 : |∑ p ∈ range (mT + 1), exactT p * u ^ p -
      ∑ p ∈ range (mT + 1), (laneInt 80 (Tp p) (Tm p) (j % M) : ℝ) / 2 ^ 64 * u ^ p| ≤ ∑ p ∈ range (mT + 1), δT p := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => ?_)
    rw [← sub_mul, abs_mul, abs_pow, abs_sub_comm]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hu) |>.trans
      (hT p (by have := Finset.mem_range.mp hp; omega))
  linarith [abs_sub_le (∑ k ∈ range G.len, G.cR k * Real.cos (2 * π * G.sR k * ((j : ℝ) / Q + η * u)))
    (∑ p ∈ range (mT + 1), exactT p * u ^ p)
    (∑ p ∈ range (mT + 1), (laneInt 80 (Tp p) (Tm p) (j % M) : ℝ) / 2 ^ 64 * u ^ p)]


lemma tailSum_append (aT sT Y : ℝ) (l1 l2 : List (ℝ × ℝ × ℝ)) :
    tailSum aT sT Y (l1 ++ l2) = tailSum aT sT Y l1 + tailSum aT sT Y l2 := by
  induction l1 with
  | nil => simp [tailSum]
  | cons p xs ih => obtain ⟨a, s, c⟩ := p; simp [tailSum, ih, add_assoc]

lemma tailSum_SGroup_le {aT sT Y L1 smax R : ℝ} (G : SGroup)
    (ha : 0 ≤ G.aR) (hsY : smax ≤ Y)
    (hsm : ∀ k < G.len, G.sR k ≤ smax)
    (hL1 : ∑ k ∈ range G.len, |G.cR k| ≤ L1)
    (hR : Real.exp (-π * G.aR * (Y - smax) ^ 2 + π * aT * (Y - sT) ^ 2) +
          Real.exp (-π * G.aR * Y ^ 2 + π * aT * (Y - sT) ^ 2) +
          2 / Real.sqrt G.aR * Real.exp (-π * (1 / G.aR) * Y ^ 2 + π * aT * (Y - sT) ^ 2) ≤ R) :
    tailSum aT sT Y G.toTriples ≤ L1 * R := by
  have hmap : ∀ n (f : ℕ → ℝ × ℝ × ℝ),
      tailSum aT sT Y ((List.range n).map f) = ∑ k ∈ range n, |(f k).2.2| * Rpair aT sT Y (f k).1 (f k).2.1 := by
    intro n f; induction n with
    | zero => simp [tailSum]
    | succ m ih => rw [List.range_succ, List.map_append, List.map_singleton, tailSum_append, ih, Finset.sum_range_succ]; simp [tailSum]
  unfold SGroup.toTriples; rw [hmap]
  calc ∑ k ∈ range G.len, |G.cR k| * Rpair aT sT Y G.aR (G.sR k)
      ≤ ∑ k ∈ range G.len, |G.cR k| * R := by
        refine Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        exact (Rpair_mono_s ha (by unfold SGroup.sR; positivity) (hsm k (Finset.mem_range.mp hk)) hsY).trans hR
    _ = (∑ k ∈ range G.len, |G.cR k|) * R := (Finset.sum_mul _ _ _).symm
    _ ≤ L1 * R := mul_le_mul_of_nonneg_right hL1 (le_trans (by positivity) hR)

lemma pairCond_of_smax {aT sT Y a s smax : ℝ}
    (ha : 0 < a) (ha1 : aT ≤ a) (ha2 : aT ≤ 1 / a) (_haT : 0 ≤ aT)
    (hs0 : 0 ≤ s) (hss : s ≤ smax) (_hsT : 0 ≤ sT)
    (h1 : a * smax - aT * sT ≤ (a - aT) * Y) (h2 : -aT * sT ≤ (1 / a - aT) * Y) :
    PairCond aT sT Y a s :=
  ⟨ha, ha1, by nlinarith, by nlinarith, ha2, by linarith⟩

end SignUnc.Swar
