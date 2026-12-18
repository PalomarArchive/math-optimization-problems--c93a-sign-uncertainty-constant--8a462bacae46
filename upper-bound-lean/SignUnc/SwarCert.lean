module


public import SignUnc.SwarBridge

@[expose] public section

namespace SignUnc.Swar

open Finset BigOperators Real Complex SignUnc SignUnc.Chk Ival.Ball


lemma lane_add_eq {W U V : Nat} (hW : 0 < W) (huv : ∀ n, lane W U n + lane W V n < 2 ^ W) :
    ∀ n, lane W (U + V) n = lane W U n + lane W V n := by
  intro n
  let L := max U V + n + 1
  have hLW : L ≤ L * W := Nat.le_mul_of_pos_right L hW
  have hUL : U < 2 ^ (L * W) :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by omega) (by omega))
  have hVL : V < 2 ^ (L * W) :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by omega) (by omega))
  conv_lhs => rw [eq_sum_lanes W L U hUL, eq_sum_lanes W L V hVL, ← Finset.sum_add_distrib]
  simp_rw [← add_mul]
  rw [lane_sum_of_lt W (fun k => lane W U k + lane W V k) L n (fun k _ => huv k)]
  simp only [show n < L by omega, ↓reduceIte]

noncomputable def laneC (W P rp rm ip im j : Nat) : ℂ :=
  ((laneInt W rp rm j : ℝ) / 2 ^ P : ℝ) + ((laneInt W ip im j : ℝ) / 2 ^ P : ℝ) * I

lemma laneC_re (W P rp rm ip im j : Nat) :
    (laneC W P rp rm ip im j).re = (laneInt W rp rm j : ℝ) / 2 ^ P := by
  unfold laneC
  rw [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero]

lemma laneC_im (W P rp rm ip im j : Nat) :
    (laneC W P rp rm ip im j).im = (laneInt W ip im j : ℝ) / 2 ^ P := by
  unfold laneC
  rw [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add]

lemma abs_int_cast_le {z : ℤ} {n : ℕ} (h : |z| ≤ (n : ℤ)) : |(z : ℝ)| ≤ (n : ℝ) := by
  have h1 : ((|z| : ℤ) : ℝ) ≤ ((n : ℤ) : ℝ) := Int.cast_le.mpr h
  simpa using h1

lemma norm_laneC_sub_mul {W P rp rm ip im j : Nat} {ar ai br bi : ℤ} {tol : ℕ}
    (hR : |(ar * br - ai * bi) - laneInt W rp rm j * (2 ^ P : ℤ)| ≤ tol)
    (hI : |(ar * bi + ai * br) - laneInt W ip im j * (2 ^ P : ℤ)| ≤ tol) :
    ‖laneC W P rp rm ip im j -
      ((((ar : ℝ) / 2 ^ P : ℝ) + ((ai : ℝ) / 2 ^ P : ℝ) * I) *
       (((br : ℝ) / 2 ^ P : ℝ) + ((bi : ℝ) / 2 ^ P : ℝ) * I))‖ ≤
      2 * (tol : ℝ) / 2 ^ (2 * P) := by
  have hP : (0 : ℝ) < 2 ^ P := by positivity
  have hP2 : (0 : ℝ) < 2 ^ (2 * P) := by positivity
  have hpow : (2 : ℝ) ^ (2 * P) = ((2 : ℝ) ^ P) ^ 2 := by rw [← pow_mul, mul_comm]
  have hRR : |(((ar : ℝ) * br - ai * bi) - (laneInt W rp rm j : ℝ) * 2 ^ P)| ≤ tol := by
    have := abs_int_cast_le hR; push_cast at this; exact this
  have hII : |(((ar : ℝ) * bi + ai * br) - (laneInt W ip im j : ℝ) * 2 ^ P)| ≤ tol := by
    have := abs_int_cast_le hI; push_cast at this; exact this
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have hre : (laneC W P rp rm ip im j -
      ((((ar : ℝ) / 2 ^ P : ℝ) + ((ai : ℝ) / 2 ^ P : ℝ) * I) *
       (((br : ℝ) / 2 ^ P : ℝ) + ((bi : ℝ) / 2 ^ P : ℝ) * I))).re =
      -((ar : ℝ) * br - ai * bi - (laneInt W rp rm j : ℝ) * 2 ^ P) / 2 ^ (2 * P) := by
    rw [Complex.sub_re, laneC_re, Complex.mul_re, Complex.add_re, Complex.add_re, Complex.add_im, Complex.add_im,
        Complex.mul_I_re, Complex.mul_I_re, Complex.mul_I_im, Complex.mul_I_im]
    simp only [Complex.ofReal_re, Complex.ofReal_im, neg_zero, add_zero, zero_add]
    rw [hpow]; field_simp; ring
  have him : (laneC W P rp rm ip im j -
      ((((ar : ℝ) / 2 ^ P : ℝ) + ((ai : ℝ) / 2 ^ P : ℝ) * I) *
       (((br : ℝ) / 2 ^ P : ℝ) + ((bi : ℝ) / 2 ^ P : ℝ) * I))).im =
      -((ar : ℝ) * bi + ai * br - (laneInt W ip im j : ℝ) * 2 ^ P) / 2 ^ (2 * P) := by
    rw [Complex.sub_im, laneC_im, Complex.mul_im, Complex.add_re, Complex.add_re, Complex.add_im, Complex.add_im,
        Complex.mul_I_re, Complex.mul_I_re, Complex.mul_I_im, Complex.mul_I_im]
    simp only [Complex.ofReal_re, Complex.ofReal_im, neg_zero, add_zero, zero_add]
    rw [hpow]; field_simp; ring
  rw [hre, him, abs_div, abs_neg, abs_div, abs_neg, abs_of_pos hP2]
  have h1 := div_le_div_of_nonneg_right hRR hP2.le
  have h2 := div_le_div_of_nonneg_right hII hP2.le
  rw [show 2 * (tol : ℝ) / 2 ^ (2 * P) = (tol : ℝ) / 2 ^ (2 * P) + (tol : ℝ) / 2 ^ (2 * P) by ring]
  linarith


theorem chirp_cert_sound {W P M N tol : ℕ}
    {crp crm cip cim drp drm dip dim : ℕ} {wrp wrm wip wim : ℕ}
    {e0 ew : ℝ}
    (he0 : 0 ≤ e0) (hew : 0 ≤ ew) (hM : 0 < M)
    (hc0 : ‖laneC W P crp crm cip cim 0 - 1‖ ≤ e0)
    (hd0 : ‖laneC W P drp drm dip dim 0 - Complex.exp (π * I / (M : ℂ))‖ ≤ e0)
    (hw : ‖((((wrp : ℤ) - wrm : ℤ) : ℝ) / 2 ^ P + ((((wip : ℤ) - wim : ℤ) : ℝ) / 2 ^ P) * I) -
            Complex.exp (2 * π * I / (M : ℂ))‖ ≤ ew)
    (hd_chk : checkCScaleConstW W W (laneMask W) (laneMask W) wrp wrm wip wim P tol N
      drp drm dip dim (drp >>> W) (drm >>> W) (dip >>> W) (dim >>> W) = true)
    (hc_chk : checkCMulStreamW W W W (laneMask W) (laneMask W) (laneMask W) P tol N
      crp crm cip cim drp drm dip dim (crp >>> W) (crm >>> W) (cip >>> W) (cim >>> W) = true)
    (hsm1 : e0 + (N : ℝ) * (2 * ew + 2 * (tol : ℝ) / 2 ^ (2 * P)) ≤ 1)
    (hsm2 : e0 + (N : ℝ) * (2 * (e0 + (N : ℝ) * (2 * ew + 2 * (tol : ℝ) / 2 ^ (2 * P))) +
      2 * (tol : ℝ) / 2 ^ (2 * P)) ≤ 1) :
    ∀ j ≤ N,
      ‖laneC W P crp crm cip cim j - Complex.exp (π * I * ((j : ℂ) ^ 2) / (M : ℂ))‖ ≤
        e0 + (j : ℝ) * (2 * (e0 + (N : ℝ) * (2 * ew + 2 * (tol : ℝ) / 2 ^ (2 * P))) +
          2 * (tol : ℝ) / 2 ^ (2 * P)) := by
  let w : ℂ := Complex.exp (2 * π * I / (M : ℂ))
  let w' : ℂ := ((((wrp : ℤ) - wrm : ℤ) : ℝ) / 2 ^ P : ℝ) + ((((wip : ℤ) - wim : ℤ) : ℝ) / 2 ^ P : ℝ) * I
  let d : ℕ → ℂ := fun j => Complex.exp (π * I * (2 * (j : ℂ) + 1) / (M : ℂ))
  let y : ℕ → ℂ := fun j => Complex.exp (π * I * ((j : ℂ) ^ 2) / (M : ℂ))
  let d' : ℕ → ℂ := fun j => laneC W P drp drm dip dim j
  let y' : ℕ → ℂ := fun j => laneC W P crp crm cip cim j
  let tolr : ℝ := 2 * (tol : ℝ) / 2 ^ (2 * P)
  have hnorm_e : ∀ θ : ℝ, ‖Complex.exp ((θ : ℂ) * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I
  have hhd := checkCScaleConstW_sound W W wrp wrm wip wim P tol N drp drm dip dim _ _ _ _ hd_chk
  have hhc := checkCMulStreamW_sound W W W P tol N crp crm cip cim drp drm dip dim _ _ _ _ hc_chk
  have hM0 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hres := quad_rec_err (α := ℂ) (N := N) (d := d) (d' := d') (y := y) (y' := y') (w := w) (w' := w')
    (e0 := e0) (ew := ew) (tol := tolr)
    he0 hew (by dsimp [tolr]; positivity)
    (by dsimp [w]; rw [show 2 * π * I / (M : ℂ) = (((2 * π / (M : ℝ) : ℝ) : ℂ)) * I by push_cast; ring, hnorm_e])
    (fun j _ => by dsimp [d]; rw [show π * I * (2 * (j : ℂ) + 1) / (M : ℂ) = (((π * (2 * (j : ℝ) + 1) / (M : ℝ) : ℝ) : ℂ)) * I by push_cast; ring, hnorm_e])
    (fun j _ => by dsimp [y]; rw [show π * I * ((j : ℂ) ^ 2) / (M : ℂ) = (((π * (j : ℝ) ^ 2 / (M : ℝ) : ℝ) : ℂ)) * I by push_cast; ring, hnorm_e])
    (by simpa [d, d'] using hd0)
    (by simpa only [w, w', Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat] using hw)
    (by simpa [y, y'] using hc0)
    (fun j _ => by dsimp [d, w]; rw [← Complex.exp_add]; congr 1; push_cast; field_simp; ring)
    (fun j _ => by dsimp [y, d]; rw [← Complex.exp_add]; congr 1; push_cast; field_simp; ring)
    (fun j hj => by
      obtain ⟨hR, hI⟩ := hhd j hj
      have hn := norm_laneC_sub_mul hR hI
      simpa only [d', w', tolr, laneC, laneInt, lane_shiftRight] using hn)
    (fun j hj => by
      obtain ⟨hR, hI⟩ := hhc j hj
      have hn := norm_laneC_sub_mul hR hI
      simpa only [y', d', tolr, laneC, laneInt, lane_shiftRight] using hn)
    hsm1 hsm2
  exact hres.2

theorem exp_rec_cert_sound {W P N tol : ℕ}
    {ep dp wp : ℕ} {c y0 Δ e0 ew : ℝ}
    (hc : 0 ≤ c) (hy0 : 0 ≤ y0) (hΔ : 0 ≤ Δ)
    (he0 : 0 ≤ e0) (hew : 0 ≤ ew)
    (he_init : |(lane W ep 0 : ℝ) / 2 ^ P - Real.exp (-π * c * y0 ^ 2)| ≤ e0)
    (hd_init : |(lane W dp 0 : ℝ) / 2 ^ P - Real.exp (-π * c * (2 * y0 * Δ + Δ ^ 2))| ≤ e0)
    (hw : |(wp : ℝ) / 2 ^ P - Real.exp (-2 * π * c * Δ ^ 2)| ≤ ew)
    (hd_chk : checkScaleConstW W W (laneMask W) (laneMask W) wp 0 P tol N dp 0 (dp >>> W) 0 = true)
    (he_chk : checkMulStreamW W W W (laneMask W) (laneMask W) (laneMask W) P tol N ep 0 dp 0 (ep >>> W) 0 = true)
    (hsm1 : e0 + (N : ℝ) * (2 * ew + (tol : ℝ) / 2 ^ (2 * P)) ≤ 1)
    (hsm2 : e0 + (N : ℝ) * (2 * (e0 + (N : ℝ) * (2 * ew + (tol : ℝ) / 2 ^ (2 * P))) +
      (tol : ℝ) / 2 ^ (2 * P)) ≤ 1) :
    ∀ j ≤ N,
      |(lane W ep j : ℝ) / 2 ^ P - Real.exp (-π * c * (y0 + j * Δ) ^ 2)| ≤
        e0 + (j : ℝ) * (2 * (e0 + (N : ℝ) * (2 * ew + (tol : ℝ) / 2 ^ (2 * P))) +
          (tol : ℝ) / 2 ^ (2 * P)) := by
  let w : ℝ := Real.exp (-2 * π * c * Δ ^ 2)
  let w' : ℝ := (wp : ℝ) / 2 ^ P
  let d : ℕ → ℝ := fun j => Real.exp (-π * c * (2 * (y0 + j * Δ) * Δ + Δ ^ 2))
  let y : ℕ → ℝ := fun j => Real.exp (-π * c * (y0 + j * Δ) ^ 2)
  let d' : ℕ → ℝ := fun j => (lane W dp j : ℝ) / 2 ^ P
  let y' : ℕ → ℝ := fun j => (lane W ep j : ℝ) / 2 ^ P
  have hhd := checkScaleConstW_sound W W wp 0 P tol N dp 0 _ 0 hd_chk
  have hhe := checkMulStreamW_sound W W W P tol N ep 0 dp 0 _ 0 he_chk
  have hP2 : (0 : ℝ) < 2 ^ (2 * P) := by positivity
  have hpow : (2 : ℝ) ^ (2 * P) = ((2 : ℝ) ^ P) ^ 2 := by rw [← pow_mul, mul_comm]
  have hres := quad_rec_err (α := ℝ) (N := N) (d := d) (d' := d') (y := y) (y' := y') (w := w) (w' := w')
    (e0 := e0) (ew := ew) (tol := (tol : ℝ) / 2 ^ (2 * P))
    he0 hew (by positivity)
    (by dsimp [w]; rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.mpr (by rw [show -2 * π * c * Δ ^ 2 = -(2 * π * c * Δ ^ 2) by ring]; exact neg_nonpos.mpr (by positivity)))
    (fun j _ => by dsimp [d]; rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.mpr (by rw [show -π * c * (2 * (y0 + j * Δ) * Δ + Δ ^ 2) = -(π * c * (2 * (y0 + j * Δ) * Δ + Δ ^ 2)) by ring]; exact neg_nonpos.mpr (by positivity)))
    (fun j _ => by dsimp [y]; rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.mpr (by rw [show -π * c * (y0 + j * Δ) ^ 2 = -(π * c * (y0 + j * Δ) ^ 2) by ring]; exact neg_nonpos.mpr (by positivity)))
    (by simpa [d, d'] using hd_init) (by simpa [w, w'] using hw) (by simpa [y, y'] using he_init)
    (fun j _ => by dsimp [d, w]; rw [← Real.exp_add]; congr 1; push_cast; ring)
    (fun j _ => by dsimp [y, d]; rw [← Real.exp_add]; congr 1; push_cast; ring)
    (fun j hj => by
      have h := hhd j hj
      simp only [laneInt, lane_zero, Nat.cast_zero, sub_zero, lane_shiftRight] at h
      have hR : |((lane W dp j : ℝ) * wp - (lane W dp (j + 1) : ℝ) * 2 ^ P)| ≤ tol := by
        have := abs_int_cast_le h; push_cast at this; exact this
      dsimp [d', w']; change |(lane W dp (j + 1) : ℝ) / 2 ^ P - (lane W dp j : ℝ) / 2 ^ P * ((wp : ℝ) / 2 ^ P)| ≤ _
      have heq : (lane W dp (j + 1) : ℝ) / 2 ^ P - (lane W dp j : ℝ) / 2 ^ P * ((wp : ℝ) / 2 ^ P) =
          -((lane W dp j : ℝ) * wp - (lane W dp (j + 1) : ℝ) * 2 ^ P) / 2 ^ (2 * P) := by
        rw [hpow]; field_simp; ring
      rw [heq, abs_div, abs_neg, abs_of_pos hP2]; exact div_le_div_of_nonneg_right hR hP2.le)
    (fun j hj => by
      have h := hhe j hj
      simp only [laneInt, lane_zero, Nat.cast_zero, sub_zero, lane_shiftRight] at h
      have hR : |((lane W ep j : ℝ) * lane W dp j - (lane W ep (j + 1) : ℝ) * 2 ^ P)| ≤ tol := by
        have := abs_int_cast_le h; push_cast at this; exact this
      dsimp [y', d']; change |(lane W ep (j + 1) : ℝ) / 2 ^ P - (lane W ep j : ℝ) / 2 ^ P * ((lane W dp j : ℝ) / 2 ^ P)| ≤ _
      have heq : (lane W ep (j + 1) : ℝ) / 2 ^ P - (lane W ep j : ℝ) / 2 ^ P * ((lane W dp j : ℝ) / 2 ^ P) =
          -((lane W ep j : ℝ) * lane W dp j - (lane W ep (j + 1) : ℝ) * 2 ^ P) / 2 ^ (2 * P) := by
        rw [hpow]; field_simp; ring
      rw [heq, abs_div, abs_neg, abs_of_pos hP2]; exact div_le_div_of_nonneg_right hR hP2.le)
    hsm1 hsm2
  simpa [y, y'] using hres.2


theorem eser_step_sound {W P p tol alStepP alStepM twoBeP twoBeM n : ℕ} {idx0 : ℤ}
    {e0p e0m e1p e1m e2p e2m : ℕ}
    {base : ℕ → ℝ} {alStep β δ0 δ1 δal δbe M0 M1 : ℝ}
    (hchk : checkEserStream W (laneMask W) P (p + 2) tol alStepP alStepM twoBeP twoBeM n idx0 e0p e0m e1p e1m e2p e2m = true)
    (hal : |(((alStepP : ℤ) - alStepM : ℤ) : ℝ) / 2 ^ P - alStep| ≤ δal)
    (hbe : |(((twoBeP : ℤ) - twoBeM : ℤ) : ℝ) / 2 ^ P - 2 * β| ≤ δbe)
    (h0 : ∀ j < n, |(laneInt W e0p e0m j : ℝ) / 2 ^ P - base j * ecoef (((idx0 + j : ℤ) : ℝ) * alStep) β p| ≤ δ0)
    (h1 : ∀ j < n, |(laneInt W e1p e1m j : ℝ) / 2 ^ P - base j * ecoef (((idx0 + j : ℤ) : ℝ) * alStep) β (p + 1)| ≤ δ1)
    (hM0 : ∀ j < n, |base j * ecoef (((idx0 + j : ℤ) : ℝ) * alStep) β p| ≤ M0)
    (hM1 : ∀ j < n, |base j * ecoef (((idx0 + j : ℤ) : ℝ) * alStep) β (p + 1)| ≤ M1)
    (_hδ0 : 0 ≤ δ0) (_hδ1 : 0 ≤ δ1) (hδal : 0 ≤ δal) (hδbe : 0 ≤ δbe) :
    ∀ j < n,
      |(laneInt W e2p e2m j : ℝ) / 2 ^ P - base j * ecoef (((idx0 + j : ℤ) : ℝ) * alStep) β (p + 2)| ≤
        ((|((idx0 + j : ℤ) : ℝ)| * (|(((alStepP : ℤ) - alStepM : ℤ) : ℝ) / 2 ^ P| * δ1 + δal * M1) +
          |(((twoBeP : ℤ) - twoBeM : ℤ) : ℝ) / 2 ^ P| * δ0 + δbe * M0 + (tol : ℝ) / 2 ^ (2 * P)) / ((p : ℝ) + 2)) := by
  have hs := checkEserStream_sound W P (p + 2) tol alStepP alStepM twoBeP twoBeM n idx0 e0p e0m e1p e1m e2p e2m hchk
  have hP2 : (0 : ℝ) < 2 ^ (2 * P) := by positivity
  have hp2 : (0 : ℝ) < (p : ℝ) + 2 := by positivity
  intro j hj
  set s : ℝ := ((idx0 + j : ℤ) : ℝ)
  set al' : ℝ := (((alStepP : ℤ) - alStepM : ℤ) : ℝ) / 2 ^ P
  set tb' : ℝ := (((twoBeP : ℤ) - twoBeM : ℤ) : ℝ) / 2 ^ P
  set v0' : ℝ := (laneInt W e0p e0m j : ℝ) / 2 ^ P
  set v1' : ℝ := (laneInt W e1p e1m j : ℝ) / 2 ^ P
  set v2' : ℝ := (laneInt W e2p e2m j : ℝ) / 2 ^ P
  set v0 : ℝ := base j * ecoef (s * alStep) β p
  set v1 : ℝ := base j * ecoef (s * alStep) β (p + 1)
  set v2 : ℝ := base j * ecoef (s * alStep) β (p + 2)
  have hrec : ((p : ℝ) + 2) * v2 = (s * alStep) * v1 + (2 * β) * v0 := by
    dsimp [v0, v1, v2]; rw [← mul_left_comm, ecoef_rec (s * alStep) β p]; ring
  have hstep : |s * al' * v1' + tb' * v0' - ((p : ℝ) + 2) * v2'| ≤ (tol : ℝ) / 2 ^ (2 * P) := by
    have hr := hs j hj
    have hRR : |((s * ((alStepP : ℤ) - alStepM : ℝ)) * (laneInt W e1p e1m j : ℝ) +
        ((twoBeP : ℤ) - twoBeM : ℝ) * (laneInt W e0p e0m j : ℝ) -
        ((p : ℝ) + 2) * (laneInt W e2p e2m j : ℝ) * 2 ^ P)| ≤ tol := by
      have := abs_int_cast_le hr; dsimp [s] at *; push_cast at this ⊢; exact this
    have hpow : (2 : ℝ) ^ (2 * P) = ((2 : ℝ) ^ P) ^ 2 := by rw [← pow_mul, mul_comm]
    have heq : s * al' * v1' + tb' * v0' - ((p : ℝ) + 2) * v2' =
        (s * ((alStepP : ℤ) - alStepM : ℝ) * (laneInt W e1p e1m j : ℝ) +
          ((twoBeP : ℤ) - twoBeM : ℝ) * (laneInt W e0p e0m j : ℝ) -
          ((p : ℝ) + 2) * (laneInt W e2p e2m j : ℝ) * 2 ^ P) / 2 ^ (2 * P) := by
      dsimp [al', tb', v0', v1', v2']
      push_cast; rw [hpow]; field_simp
    rw [heq, abs_div, abs_of_pos hP2]; exact div_le_div_of_nonneg_right hRR hP2.le
  have hdiff : ((p : ℝ) + 2) * (v2' - v2) =
      -(s * al' * v1' + tb' * v0' - ((p : ℝ) + 2) * v2') +
      s * (al' * (v1' - v1) + (al' - alStep) * v1) +
      (tb' * (v0' - v0) + (tb' - 2 * β) * v0) := by linarith [hrec]
  have hbound : |((p : ℝ) + 2) * (v2' - v2)| ≤
      |s| * (|al'| * δ1 + δal * M1) + |tb'| * δ0 + δbe * M0 + (tol : ℝ) / 2 ^ (2 * P) := by
    rw [hdiff]
    have t1 : |-(s * al' * v1' + tb' * v0' - ((p : ℝ) + 2) * v2')| ≤ (tol : ℝ) / 2 ^ (2 * P) := by rwa [abs_neg]
    have t2 : |s * (al' * (v1' - v1) + (al' - alStep) * v1)| ≤ |s| * (|al'| * δ1 + δal * M1) := by
      rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      calc _ ≤ |al' * (v1' - v1)| + |(al' - alStep) * v1| := abs_add_le _ _
        _ = |al'| * |v1' - v1| + |al' - alStep| * |v1| := by rw [abs_mul, abs_mul]
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (h1 j hj) (abs_nonneg _))
            (mul_le_mul hal (hM1 j hj) (abs_nonneg _) hδal)
    have t3 : |tb' * (v0' - v0) + (tb' - 2 * β) * v0| ≤ |tb'| * δ0 + δbe * M0 := by
      calc _ ≤ |tb' * (v0' - v0)| + |(tb' - 2 * β) * v0| := abs_add_le _ _
        _ = |tb'| * |v0' - v0| + |tb' - 2 * β| * |v0| := by rw [abs_mul, abs_mul]
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (h0 j hj) (abs_nonneg _))
            (mul_le_mul hbe (hM0 j hj) (abs_nonneg _) hδbe)
    calc _ ≤ |-(s * al' * v1' + tb' * v0' - ((p : ℝ) + 2) * v2') + s * (al' * (v1' - v1) + (al' - alStep) * v1)| +
              |tb' * (v0' - v0) + (tb' - 2 * β) * v0| := abs_add_le _ _
      _ ≤ |-(s * al' * v1' + tb' * v0' - ((p : ℝ) + 2) * v2')| + |s * (al' * (v1' - v1) + (al' - alStep) * v1)| +
              |tb' * (v0' - v0) + (tb' - 2 * β) * v0| := by gcongr; exact abs_add_le _ _
      _ ≤ _ := by linarith
  rw [abs_mul, abs_of_pos hp2] at hbound
  exact (le_div_iff₀ hp2).mpr (by linarith)


lemma poly_trunc_prod_eq (m : ℕ) (E T : ℕ → ℝ) (mE mT : ℕ) (u : ℝ) :
    (∑ q ∈ range (mE + 1), E q * u ^ q) * (∑ r ∈ range (mT + 1), T r * u ^ r) -
    ∑ i ∈ range (m + 1), (∑ q ∈ range (i + 1),
      (if q < mE + 1 then E q else 0) * (if i - q < mT + 1 then T (i - q) else 0)) * u ^ i =
    ∑ q ∈ range (mE + 1), ∑ r ∈ range (mT + 1), if m < q + r then E q * T r * u ^ (q + r) else 0 := by
  have h1 : (∑ q ∈ range (mE + 1), E q * u ^ q) * (∑ r ∈ range (mT + 1), T r * u ^ r) =
      ∑ q ∈ range (mE + 1), ∑ r ∈ range (mT + 1), E q * T r * u ^ (q + r) := by
    rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
    refine sum_congr rfl fun q _ => sum_congr rfl fun r _ => by rw [pow_add]; ring
  have h2 : ∑ i ∈ range (m + 1), (∑ q ∈ range (i + 1),
      (if q < mE + 1 then E q else 0) * (if i - q < mT + 1 then T (i - q) else 0)) * u ^ i =
      ∑ q ∈ range (mE + 1), ∑ r ∈ range (mT + 1), if q + r ≤ m then E q * T r * u ^ (q + r) else 0 := by
    have hsplit : ∀ q ∈ range (mE + 1), ∀ r ∈ range (mT + 1),
        (if q + r ≤ m then E q * T r * u ^ (q + r) else 0) =
        ∑ i ∈ range (m + 1), if q + r = i then E q * T r * u ^ i else 0 := by
      intro q _ r _
      by_cases hqr : q + r ≤ m
      · simp only [hqr, ↓reduceIte]; rw [Finset.sum_eq_single (q + r)]
        · simp
        · intro i _ hne; simp [Ne.symm hne]
        · intro hc; exact absurd (Finset.mem_range.mpr (by omega)) hc
      · simp only [hqr, ↓reduceIte]; rw [Finset.sum_eq_zero]
        intro i hi; have := Finset.mem_range.mp hi; simp [show ¬ q + r = i by omega]
    conv_rhs =>
      rw [sum_congr rfl fun q hq => sum_congr rfl fun r hr => hsplit q hq r hr]
    simp_rw [Finset.sum_comm (s := range (mT + 1)) (t := range (m + 1))]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    calc ∑ q ∈ range (i + 1), (if q < mE + 1 then E q else 0) * (if i - q < mT + 1 then T (i - q) else 0) * u ^ i
        = ∑ q ∈ range (i + 1), if q < mE + 1 then (if i - q < mT + 1 then E q * T (i - q) * u ^ i else 0) else 0 := by
          refine sum_congr rfl fun q _ => by split_ifs <;> ring
      _ = ∑ q ∈ range (mE + 1), if q ≤ i then (if i - q < mT + 1 then E q * T (i - q) * u ^ i else 0) else 0 := by
          rw [← Finset.sum_filter (p := fun q => q < mE + 1)]
          conv_rhs => rw [← Finset.sum_filter (p := fun q => q ≤ i)]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext q; simp only [Finset.mem_filter, Finset.mem_range]; omega
      _ = ∑ q ∈ range (mE + 1), ∑ r ∈ range (mT + 1), if q + r = i then E q * T r * u ^ i else 0 := by
          refine sum_congr rfl fun q _ => ?_
          by_cases hqi : q ≤ i
          · simp only [hqi, ↓reduceIte]
            by_cases hr : i - q < mT + 1
            · simp only [hr, ↓reduceIte]
              rw [Finset.sum_eq_single (i - q)]
              · simp [show q + (i - q) = i by omega]
              · intro r _ hne; simp [show ¬ q + r = i by omega]
              · intro hc; exact absurd (Finset.mem_range.mpr hr) hc
            · simp only [hr, ↓reduceIte]; symm; refine Finset.sum_eq_zero fun r hrm => ?_
              have := Finset.mem_range.mp hrm; simp [show ¬ q + r = i by omega]
          · simp only [hqi, ↓reduceIte]; symm; refine Finset.sum_eq_zero fun r _ => ?_
            simp [show ¬ q + r = i by omega]
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine sum_congr rfl fun q _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine sum_congr rfl fun r _ => ?_
  by_cases h : q + r ≤ m
  · simp [h, show ¬ m < q + r by omega]
  · simp [h, show m < q + r by omega]

theorem fourier_prod_err {m mE mT : ℕ} {f h rE rT Hmax Emax : ℝ} {E T : ℕ → ℝ} {u : ℝ}
    (hu : |u| ≤ 1) (hrE : 0 ≤ rE) (_hrT : 0 ≤ rT) (hEmax : 0 ≤ Emax)
    (hf : |f - ∑ q ∈ range (mE + 1), E q * u ^ q| ≤ rE)
    (hh : |h - ∑ r ∈ range (mT + 1), T r * u ^ r| ≤ rT)
    (hH : |h| ≤ Hmax)
    (hEp : |∑ q ∈ range (mE + 1), E q * u ^ q| ≤ Emax) :
    |f * h - ∑ i ∈ range (m + 1), (∑ q ∈ range (i + 1),
      (if q < mE + 1 then E q else 0) * (if i - q < mT + 1 then T (i - q) else 0)) * u ^ i| ≤
    rE * Hmax + Emax * rT +
      ∑ q ∈ range (mE + 1), ∑ r ∈ range (mT + 1), if m < q + r then |E q| * |T r| else 0 := by
  set PE := ∑ q ∈ range (mE + 1), E q * u ^ q
  set PT := ∑ r ∈ range (mT + 1), T r * u ^ r
  set P := ∑ i ∈ range (m + 1), (∑ q ∈ range (i + 1),
      (if q < mE + 1 then E q else 0) * (if i - q < mT + 1 then T (i - q) else 0)) * u ^ i
  have hdecomp : f * h - P = (f - PE) * h + PE * (h - PT) + (PE * PT - P) := by ring
  rw [hdecomp]
  have t1 : |(f - PE) * h| ≤ rE * Hmax := by rw [abs_mul]; exact mul_le_mul hf hH (abs_nonneg _) hrE
  have t2 : |PE * (h - PT)| ≤ Emax * rT := by rw [abs_mul]; exact mul_le_mul hEp hh (abs_nonneg _) hEmax
  have t3 : |PE * PT - P| ≤ ∑ q ∈ range (mE + 1), ∑ r ∈ range (mT + 1), if m < q + r then |E q| * |T r| else 0 := by
    rw [poly_trunc_prod_eq m E T mE mT u]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => ?_)
    split_ifs
    · rw [abs_mul, abs_mul, abs_pow]
      exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (pow_le_one₀ (abs_nonneg _) hu)
    · simp
  calc _ ≤ |(f - PE) * h + PE * (h - PT)| + |PE * PT - P| := abs_add_le _ _
    _ ≤ |(f - PE) * h| + |PE * (h - PT)| + |PE * PT - P| := by gcongr; exact abs_add_le _ _
    _ ≤ _ := by linarith

theorem pos_of_scaled_lb {f P_int K : ℝ} (hP : K < P_int) (herr : P_int - K ≤ f * 2 ^ (128 : ℕ)) :
    0 < f := by
  have h128 : (0 : ℝ) < 2 ^ (128 : ℕ) := by positivity
  nlinarith

end SignUnc.Swar
