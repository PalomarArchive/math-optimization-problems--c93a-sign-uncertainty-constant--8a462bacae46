module

public import SignUnc.SwarUpperBase
public import SUCert.SwarSp_A_1
import SignUnc.SwarUpperFt_A_5

@[expose] public section

namespace SignUnc.Swar

open Finset BigOperators Real SignUnc SignUnc.Chk Ival.Ball

private lemma gtc_eq_base (a QR : ℝ) (p d : ℕ) :
    Real.exp (-π * a * ((d : ℝ) / QR) ^ 2) *
      ecoef (((0 + (d : ℤ) : ℤ) : ℝ) * (-2 * π * a * (1 / (2 * QR)) / QR)) (-π * a * (1 / (2 * QR)) ^ 2) p =
    gtc a (1 / (2 * QR)) p ((d : ℝ) / QR) := by
  unfold gtc; refine congrArg _ (congrArg (fun x => ecoef x _ _) ?_); push_cast; ring

noncomputable def sp_A_1_BpFn : ℕ → ℕ | 0 => sp_A_1_Bp_0 | 1 => sp_A_1_Bp_1 | 2 => sp_A_1_Bp_2 | 3 => sp_A_1_Bp_3 | 4 => sp_A_1_Bp_4 | _ => 0
noncomputable def sp_A_1_BmFn : ℕ → ℕ | 0 => sp_A_1_Bm_0 | 1 => sp_A_1_Bm_1 | 2 => sp_A_1_Bm_2 | 3 => sp_A_1_Bm_3 | 4 => sp_A_1_Bm_4 | _ => 0
lemma sp_A_1_B_bd (p t : ℕ) : lane 80 (sp_A_1_BpFn p) t < 2 ^ 74 ∧ lane 80 (sp_A_1_BmFn p) t < 2 ^ 74 := by
  match p with
  | 0 => have h := sp_A_1_pbd_0; simp only [Bool.and_eq_true] at h; exact ⟨lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.1.2 t) (Nat.pow_le_pow_right (by omega) (by omega)), lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.2 t) (Nat.pow_le_pow_right (by omega) (by omega))⟩
  | 1 => have h := sp_A_1_pbd_1; simp only [Bool.and_eq_true] at h; exact ⟨lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.1.2 t) (Nat.pow_le_pow_right (by omega) (by omega)), lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.2 t) (Nat.pow_le_pow_right (by omega) (by omega))⟩
  | 2 => have h := sp_A_1_pbd_2; simp only [Bool.and_eq_true] at h; exact ⟨lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.1.2 t) (Nat.pow_le_pow_right (by omega) (by omega)), lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.2 t) (Nat.pow_le_pow_right (by omega) (by omega))⟩
  | 3 => have h := sp_A_1_pbd_3; simp only [Bool.and_eq_true] at h; exact ⟨lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.1.2 t) (Nat.pow_le_pow_right (by omega) (by omega)), lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.2 t) (Nat.pow_le_pow_right (by omega) (by omega))⟩
  | 4 => have h := sp_A_1_pbd_4; simp only [Bool.and_eq_true] at h; exact ⟨lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.1.2 t) (Nat.pow_le_pow_right (by omega) (by omega)), lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.2 t) (Nat.pow_le_pow_right (by omega) (by omega))⟩
  | _ + 5 => simp [sp_A_1_BpFn, sp_A_1_BmFn, lane_zero]
lemma sp_A_1_phi0_sound : ∀ d ≤ 2034, |(lane 80 sp_A_1_phip_0 d : ℝ) / 2 ^ 64 - Real.exp (-π * SG1.aR * ((d : ℝ) / 512) ^ 2)| ≤ ((152544959 : ℝ) / 10000000000000000000) := by
  have hrec := sp_A_1_rec; simp only [Bool.and_eq_true, beq_iff_eq] at hrec
  have hd0 := exp_pi_near (by omega : 0 < 524288) c_sp_A_1_d0
  have hw := exp_pi_near (by omega : 0 < 262144) c_sp_A_1_w
  have hdw := checkScaleConstW_of_forall 80 80 18446523005104471314 0 64 36893488147419103232 2034 _ 0 _ 0 (fun j hj => by simpa using checkScaleConstChk_sound 256 80 80 18446523005104471314 0 64 36893488147419103232 8 0 2034 _ 0 _ 0 hrec.1.2 j (by omega) (by omega))
  have hew := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 2034 _ 0 _ 0 _ 0 (fun j hj => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 8 0 2034 _ 0 _ 0 _ 0 hrec.2 j (by omega) (by omega))
  have her := exp_rec_cert_sound (W := 80) (P := 64) (N := 2034) (tol := 36893488147419103232) (c := SG1.aR) (y0 := 0) (Δ := 1 / 512) (e0 := 16 / 2 ^ 64) (ew := 16 / 2 ^ 64) (by norm_num [SG1, SGroup.aR]) (by norm_num) (by norm_num) (by positivity) (by positivity) (by rw [hrec.1.1.1]; norm_num) (by rw [hrec.1.1.2]; convert hd0 using 3; simp [SG1, SGroup.aR]; ring) (by convert hw using 3; simp [SG1, SGroup.aR]; ring) hdw hew (by norm_num) (by norm_num)
  intro d hd; have h := her d hd; rw [zero_add, show (d : ℝ) * (1 / 512) = (d : ℝ) / 512 by ring] at h
  exact h.trans (by (have hdR : (d : ℝ) ≤ 2034 := by exact_mod_cast hd); push_cast; linarith only [hdR])
private lemma sp_A_1_al : |(((0 : ℤ) - 110534964875444 : ℤ) : ℝ) / 2 ^ 64 - (-2 * π * SG1.aR * (1 / (2 * 512)) / 512)| ≤ 16 / 2 ^ 64 := by
  have h := pi_mul_near (by omega : 0 < 524288) c_sp_A_1_al; convert h using 2; simp [SG1, SGroup.aR]; ring
private lemma sp_A_1_tb : |(((0 : ℤ) - 55267482437722 : ℤ) : ℝ) / 2 ^ 64 - 2 * (-π * SG1.aR * (1 / (2 * 512)) ^ 2)| ≤ 16 / 2 ^ 64 := by
  have h := pi_mul_near (by omega : 0 < 1048576) c_sp_A_1_tb; convert h using 2; simp [SG1, SGroup.aR]; ring
private lemma sp_A_1_phi_0 : ∀ d ≤ 2034, |(laneInt 80 sp_A_1_phip_0 sp_A_1_phim_0 d : ℝ) / 2 ^ 64 - gtc SG1.aR (1 / (2 * 512)) 0 ((d : ℝ) / 512)| ≤ ((152544959 : ℝ) / 10000000000000000000) := fun d hd => by
  simpa [gtc, sp_A_1_phim_0, laneInt, lane_zero] using sp_A_1_phi0_sound d hd
private lemma sp_A_1_phi_1 : ∀ d ≤ 2034, |(laneInt 80 sp_A_1_phip_1 sp_A_1_phim_1 d : ℝ) / 2 ^ 64 - gtc SG1.aR (1 / (2 * 512)) 1 ((d : ℝ) / 512)| ≤ ((23681209 : ℝ) / 125000000000000000000) := fun d hd => by
  have hpbd0 := sp_A_1_pbd_0; simp only [Bool.and_eq_true] at hpbd0
  have hes1 := checkEserStream_of_forall 80 64 1 36893488147419103232 0 110534964875444 0 0 2035 0 0 0 sp_A_1_phip_0 0 sp_A_1_phip_1 sp_A_1_phim_1 (fun k hk => by simpa using checkEserChk_sound 256 80 64 1 36893488147419103232 0 110534964875444 0 0 8 0 2035 0 0 0 _ _ _ _ sp_A_1_eser_1 k (by omega) (by omega))
  have hm := mul_idx_scale_sound (by omega : 0 < 1) hes1 sp_A_1_al (u := fun k => gtc SG1.aR (1 / (2 * 512)) 0 ((k : ℝ) / 512)) (δu := ((152544959 : ℝ) / 10000000000000000000)) (Mu := (2 : ℝ) ^ 65 / 2 ^ 64 + ((152544959 : ℝ) / 10000000000000000000)) (fun k hk => by simpa [sp_A_1_phim_0] using sp_A_1_phi_0 k (by omega)) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hpbd0.1.1.1 hpbd0.1.1.2 (sp_A_1_phi_0 k (by omega))) (by positivity) (by positivity) d (by omega)
  rw [show gtc SG1.aR (1 / (2 * 512)) 1 ((d : ℝ) / 512) = ((0 + (d : ℤ) : ℤ) : ℝ) * (-2 * π * SG1.aR * (1 / (2 * 512)) / 512) * gtc SG1.aR (1 / (2 * 512)) 0 ((d : ℝ) / 512) / (1 : ℕ) by simp [gtc]; ring]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)]
  have hdR : (d : ℝ) ≤ 2034 := by exact_mod_cast hd
  norm_num; linarith only [hdR]
private lemma sp_A_1_phi_2 : ∀ d ≤ 2034, |(laneInt 80 sp_A_1_phip_2 sp_A_1_phim_2 d : ℝ) / 2 ^ 64 - gtc SG1.aR (1 / (2 * 512)) 2 ((d : ℝ) / 512)| ≤ ((117999831 : ℝ) / 100000000000000000000000) := fun d hd => by
  have hp0 := sp_A_1_pbd_0; have hp1 := sp_A_1_pbd_1; simp only [Bool.and_eq_true] at hp0 hp1
  have hes := checkEserStream_of_forall 80 64 2 36893488147419103232 0 110534964875444 0 55267482437722 2035 0 sp_A_1_phip_0 sp_A_1_phim_0 sp_A_1_phip_1 sp_A_1_phim_1 sp_A_1_phip_2 sp_A_1_phim_2 (fun k hk => by simpa using checkEserChk_sound 256 80 64 2 36893488147419103232 0 110534964875444 0 55267482437722 8 0 2035 0 _ _ _ _ _ _ sp_A_1_eser_2 k (by omega) (by omega))
  have hm := eser_step_sound (p := 0) hes sp_A_1_al sp_A_1_tb (base := fun k => Real.exp (-π * SG1.aR * ((k : ℝ) / 512) ^ 2)) (δ0 := ((152544959 : ℝ) / 10000000000000000000)) (δ1 := ((23681209 : ℝ) / 125000000000000000000)) (M0 := (2 : ℝ) ^ 65 / 2 ^ 64 + ((152544959 : ℝ) / 10000000000000000000)) (M1 := (2 : ℝ) ^ 55 / 2 ^ 64 + ((23681209 : ℝ) / 125000000000000000000)) (fun k hk => by rw [gtc_eq_base]; exact sp_A_1_phi_0 k (by omega)) (fun k hk => by rw [gtc_eq_base]; exact sp_A_1_phi_1 k (by omega)) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp0.1.1.1 hp0.1.1.2 (by rw [gtc_eq_base]; exact sp_A_1_phi_0 k (by omega))) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp1.1.1.1 hp1.1.1.2 (by rw [gtc_eq_base]; exact sp_A_1_phi_1 k (by omega))) (by positivity) (by positivity) (by positivity) (by positivity) d (by omega)
  rw [← gtc_eq_base SG1.aR 512 2 d]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)]
  have hdR : (d : ℝ) ≤ 2034 := by exact_mod_cast hd
  norm_num; linarith only [hdR]
private lemma sp_A_1_phi_3 : ∀ d ≤ 2034, |(laneInt 80 sp_A_1_phip_3 sp_A_1_phim_3 d : ℝ) / 2 ^ 64 - gtc SG1.aR (1 / (2 * 512)) 3 ((d : ℝ) / 512)| ≤ ((251950993 : ℝ) / 50000000000000000000000000) := fun d hd => by
  have hp0 := sp_A_1_pbd_1; have hp1 := sp_A_1_pbd_2; simp only [Bool.and_eq_true] at hp0 hp1
  have hes := checkEserStream_of_forall 80 64 3 55340232221128654848 0 110534964875444 0 55267482437722 2035 0 sp_A_1_phip_1 sp_A_1_phim_1 sp_A_1_phip_2 sp_A_1_phim_2 sp_A_1_phip_3 sp_A_1_phim_3 (fun k hk => by simpa using checkEserChk_sound 256 80 64 3 55340232221128654848 0 110534964875444 0 55267482437722 8 0 2035 0 _ _ _ _ _ _ sp_A_1_eser_3 k (by omega) (by omega))
  have hm := eser_step_sound (p := 1) hes sp_A_1_al sp_A_1_tb (base := fun k => Real.exp (-π * SG1.aR * ((k : ℝ) / 512) ^ 2)) (δ0 := ((23681209 : ℝ) / 125000000000000000000)) (δ1 := ((117999831 : ℝ) / 100000000000000000000000)) (M0 := (2 : ℝ) ^ 55 / 2 ^ 64 + ((23681209 : ℝ) / 125000000000000000000)) (M1 := (2 : ℝ) ^ 45 / 2 ^ 64 + ((117999831 : ℝ) / 100000000000000000000000)) (fun k hk => by rw [gtc_eq_base]; exact sp_A_1_phi_1 k (by omega)) (fun k hk => by rw [gtc_eq_base]; exact sp_A_1_phi_2 k (by omega)) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp0.1.1.1 hp0.1.1.2 (by rw [gtc_eq_base]; exact sp_A_1_phi_1 k (by omega))) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp1.1.1.1 hp1.1.1.2 (by rw [gtc_eq_base]; exact sp_A_1_phi_2 k (by omega))) (by positivity) (by positivity) (by positivity) (by positivity) d (by omega)
  rw [← gtc_eq_base SG1.aR 512 3 d]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)]
  have hdR : (d : ℝ) ≤ 2034 := by exact_mod_cast hd
  norm_num; linarith only [hdR]
private lemma sp_A_1_phi_4 : ∀ d ≤ 2034, |(laneInt 80 sp_A_1_phip_4 sp_A_1_phim_4 d : ℝ) / 2 ^ 64 - gtc SG1.aR (1 / (2 * 512)) 4 ((d : ℝ) / 512)| ≤ ((56896491 : ℝ) / 1000000000000000000000000000) := fun d hd => by
  have hp0 := sp_A_1_pbd_2; have hp1 := sp_A_1_pbd_3; simp only [Bool.and_eq_true] at hp0 hp1
  have hes := checkEserStream_of_forall 80 64 4 55340232221128654848 0 110534964875444 0 55267482437722 2035 0 sp_A_1_phip_2 sp_A_1_phim_2 sp_A_1_phip_3 sp_A_1_phim_3 sp_A_1_phip_4 sp_A_1_phim_4 (fun k hk => by simpa using checkEserChk_sound 256 80 64 4 55340232221128654848 0 110534964875444 0 55267482437722 8 0 2035 0 _ _ _ _ _ _ sp_A_1_eser_4 k (by omega) (by omega))
  have hm := eser_step_sound (p := 2) hes sp_A_1_al sp_A_1_tb (base := fun k => Real.exp (-π * SG1.aR * ((k : ℝ) / 512) ^ 2)) (δ0 := ((117999831 : ℝ) / 100000000000000000000000)) (δ1 := ((251950993 : ℝ) / 50000000000000000000000000)) (M0 := (2 : ℝ) ^ 45 / 2 ^ 64 + ((117999831 : ℝ) / 100000000000000000000000)) (M1 := (2 : ℝ) ^ 35 / 2 ^ 64 + ((251950993 : ℝ) / 50000000000000000000000000)) (fun k hk => by rw [gtc_eq_base]; exact sp_A_1_phi_2 k (by omega)) (fun k hk => by rw [gtc_eq_base]; exact sp_A_1_phi_3 k (by omega)) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp0.1.1.1 hp0.1.1.2 (by rw [gtc_eq_base]; exact sp_A_1_phi_2 k (by omega))) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp1.1.1.1 hp1.1.1.2 (by rw [gtc_eq_base]; exact sp_A_1_phi_3 k (by omega))) (by positivity) (by positivity) (by positivity) (by positivity) d (by omega)
  rw [← gtc_eq_base SG1.aR 512 4 d]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)]
  have hdR : (d : ℝ) ≤ 2034 := by exact_mod_cast hd
  norm_num; linarith only [hdR]
private lemma sp_A_1_Bp_0_sound {j : ℕ} (hj1 : 282 ≤ j) (hj2 : j < 8192) :
    |(laneInt 80 sp_A_1_Bp_0 sp_A_1_Bm_0 (j - 282) : ℝ) / 2 ^ 64 - ∑ k ∈ range SG1.len, SG1.cR k * ((if ((((j : ℕ) : ℤ) - ((k * 256 : ℕ) : ℤ)).natAbs) ≤ 2034 then gtc SG1.aR (1 / (2 * 512)) 0 (((((j : ℕ) : ℤ) - ((k * 256 : ℕ) : ℤ) : ℤ) : ℝ) / 512) else 0) + (if j + k * 256 ≤ 2034 then gtc SG1.aR (1 / (2 * 512)) 0 (((j + k * 256 : ℕ) : ℝ) / 512) else 0))| ≤ ((864337607 : ℝ) / 1000000000000000000) := by
  have hpbd := sp_A_1_pbd_0; simp only [Bool.and_eq_true] at hpbd
  have hjt : 282 + (j - 282) = j := by omega
  have hc := spatial_conv_sym_sound (G := SG1) (Q := 512) (stride := 256) (mOff := 1536) (mirCnt := 7) (nSub := 40) (D := 2034) (j0 := 282) (lenOut := 7910) (B := 65) (tol := 36893488147419103232) (cs := 256) (chunks := 31) (p := 0) (by omega) (by omega) (by omega) (by norm_num) (by omega) (by dsimp [SG1]; omega) (by norm_num) (by norm_num) (by norm_num) (fun k _ => by have := cb_lane (by omega) (by norm_num) g1_cp_bd k; rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun k _ => by have := cb_lane (by omega) (by norm_num) g1_cm_bd k; rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.1 d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.2 d) (Nat.pow_le_pow_right (by omega) (by omega))) SG1_l1 (by positivity) sp_A_1_phi_0 (fun k hk t ht hle => by dsimp [SG1] at hk; omega) (fun k hk t ht hle => by dsimp [SG1] at hk; omega) sp_A_1_conv_0 (j - 282) (by omega)
  rw [hjt] at hc; exact hc.trans (by push_cast; norm_num)
private lemma sp_A_1_Bp_1_sound {j : ℕ} (hj1 : 282 ≤ j) (hj2 : j < 8192) :
    |(laneInt 80 sp_A_1_Bp_1 sp_A_1_Bm_1 (j - 282) : ℝ) / 2 ^ 64 - ∑ k ∈ range SG1.len, SG1.cR k * ((if ((((j : ℕ) : ℤ) - ((k * 256 : ℕ) : ℤ)).natAbs) ≤ 2034 then gtc SG1.aR (1 / (2 * 512)) 1 (((((j : ℕ) : ℤ) - ((k * 256 : ℕ) : ℤ) : ℤ) : ℝ) / 512) else 0) + (if j + k * 256 ≤ 2034 then gtc SG1.aR (1 / (2 * 512)) 1 (((j + k * 256 : ℕ) : ℝ) / 512) else 0))| ≤ ((21468881 : ℝ) / 2000000000000000000) := by
  have hpbd := sp_A_1_pbd_1; simp only [Bool.and_eq_true] at hpbd
  have hjt : 282 + (j - 282) = j := by omega
  have hc := spatial_conv_sym_sound (G := SG1) (Q := 512) (stride := 256) (mOff := 1536) (mirCnt := 7) (nSub := 40) (D := 2034) (j0 := 282) (lenOut := 7910) (B := 65) (tol := 36893488147419103232) (cs := 256) (chunks := 31) (p := 1) (by omega) (by omega) (by omega) (by norm_num) (by omega) (by dsimp [SG1]; omega) (by norm_num) (by norm_num) (by norm_num) (fun k _ => by have := cb_lane (by omega) (by norm_num) g1_cp_bd k; rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun k _ => by have := cb_lane (by omega) (by norm_num) g1_cm_bd k; rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.1 d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.2 d) (Nat.pow_le_pow_right (by omega) (by omega))) SG1_l1 (by positivity) sp_A_1_phi_1 (fun k hk t ht hle => by dsimp [SG1] at hk; omega) (fun k hk t ht hle => by dsimp [SG1] at hk; omega) sp_A_1_conv_1 (j - 282) (by omega)
  rw [hjt] at hc; exact hc.trans (by push_cast; norm_num)
private lemma sp_A_1_Bp_2_sound {j : ℕ} (hj1 : 282 ≤ j) (hj2 : j < 8192) :
    |(laneInt 80 sp_A_1_Bp_2 sp_A_1_Bm_2 (j - 282) : ℝ) / 2 ^ 64 - ∑ k ∈ range SG1.len, SG1.cR k * ((if ((((j : ℕ) : ℤ) - ((k * 256 : ℕ) : ℤ)).natAbs) ≤ 2034 then gtc SG1.aR (1 / (2 * 512)) 2 (((((j : ℕ) : ℤ) - ((k * 256 : ℕ) : ℤ) : ℤ) : ℝ) / 512) else 0) + (if j + k * 256 ≤ 2034 then gtc SG1.aR (1 / (2 * 512)) 2 (((j + k * 256 : ℕ) : ℝ) / 512) else 0))| ≤ ((13372039 : ℝ) / 200000000000000000000) := by
  have hpbd := sp_A_1_pbd_2; simp only [Bool.and_eq_true] at hpbd
  have hjt : 282 + (j - 282) = j := by omega
  have hc := spatial_conv_sym_sound (G := SG1) (Q := 512) (stride := 256) (mOff := 1536) (mirCnt := 7) (nSub := 40) (D := 2034) (j0 := 282) (lenOut := 7910) (B := 65) (tol := 36893488147419103232) (cs := 256) (chunks := 31) (p := 2) (by omega) (by omega) (by omega) (by norm_num) (by omega) (by dsimp [SG1]; omega) (by norm_num) (by norm_num) (by norm_num) (fun k _ => by have := cb_lane (by omega) (by norm_num) g1_cp_bd k; rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun k _ => by have := cb_lane (by omega) (by norm_num) g1_cm_bd k; rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.1 d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.2 d) (Nat.pow_le_pow_right (by omega) (by omega))) SG1_l1 (by positivity) sp_A_1_phi_2 (fun k hk t ht hle => by dsimp [SG1] at hk; omega) (fun k hk t ht hle => by dsimp [SG1] at hk; omega) sp_A_1_conv_2 (j - 282) (by omega)
  rw [hjt] at hc; exact hc.trans (by push_cast; norm_num)
private lemma sp_A_1_Bp_3_sound {j : ℕ} (hj1 : 282 ≤ j) (hj2 : j < 8192) :
    |(laneInt 80 sp_A_1_Bp_3 sp_A_1_Bm_3 (j - 282) : ℝ) / 2 ^ 64 - ∑ k ∈ range SG1.len, SG1.cR k * ((if ((((j : ℕ) : ℤ) - ((k * 256 : ℕ) : ℤ)).natAbs) ≤ 2034 then gtc SG1.aR (1 / (2 * 512)) 3 (((((j : ℕ) : ℤ) - ((k * 256 : ℕ) : ℤ) : ℤ) : ℝ) / 512) else 0) + (if j + k * 256 ≤ 2034 then gtc SG1.aR (1 / (2 * 512)) 3 (((j + k * 256 : ℕ) : ℝ) / 512) else 0))| ≤ ((285625189 : ℝ) / 1000000000000000000000000) := by
  have hpbd := sp_A_1_pbd_3; simp only [Bool.and_eq_true] at hpbd
  have hjt : 282 + (j - 282) = j := by omega
  have hc := spatial_conv_sym_sound (G := SG1) (Q := 512) (stride := 256) (mOff := 1536) (mirCnt := 7) (nSub := 40) (D := 2034) (j0 := 282) (lenOut := 7910) (B := 65) (tol := 36893488147419103232) (cs := 256) (chunks := 31) (p := 3) (by omega) (by omega) (by omega) (by norm_num) (by omega) (by dsimp [SG1]; omega) (by norm_num) (by norm_num) (by norm_num) (fun k _ => by have := cb_lane (by omega) (by norm_num) g1_cp_bd k; rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun k _ => by have := cb_lane (by omega) (by norm_num) g1_cm_bd k; rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.1 d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.2 d) (Nat.pow_le_pow_right (by omega) (by omega))) SG1_l1 (by positivity) sp_A_1_phi_3 (fun k hk t ht hle => by dsimp [SG1] at hk; omega) (fun k hk t ht hle => by dsimp [SG1] at hk; omega) sp_A_1_conv_3 (j - 282) (by omega)
  rw [hjt] at hc; exact hc.trans (by push_cast; norm_num)
private lemma sp_A_1_Bp_4_sound {j : ℕ} (hj1 : 282 ≤ j) (hj2 : j < 8192) :
    |(laneInt 80 sp_A_1_Bp_4 sp_A_1_Bm_4 (j - 282) : ℝ) / 2 ^ 64 - ∑ k ∈ range SG1.len, SG1.cR k * ((if ((((j : ℕ) : ℤ) - ((k * 256 : ℕ) : ℤ)).natAbs) ≤ 2034 then gtc SG1.aR (1 / (2 * 512)) 4 (((((j : ℕ) : ℤ) - ((k * 256 : ℕ) : ℤ) : ℤ) : ℝ) / 512) else 0) + (if j + k * 256 ≤ 2034 then gtc SG1.aR (1 / (2 * 512)) 4 (((j + k * 256 : ℕ) : ℝ) / 512) else 0))| ≤ ((66644841 : ℝ) / 20000000000000000000000000) := by
  have hpbd := sp_A_1_pbd_4; simp only [Bool.and_eq_true] at hpbd
  have hjt : 282 + (j - 282) = j := by omega
  have hc := spatial_conv_sym_sound (G := SG1) (Q := 512) (stride := 256) (mOff := 1536) (mirCnt := 7) (nSub := 40) (D := 2034) (j0 := 282) (lenOut := 7910) (B := 65) (tol := 36893488147419103232) (cs := 256) (chunks := 31) (p := 4) (by omega) (by omega) (by omega) (by norm_num) (by omega) (by dsimp [SG1]; omega) (by norm_num) (by norm_num) (by norm_num) (fun k _ => by have := cb_lane (by omega) (by norm_num) g1_cp_bd k; rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun k _ => by have := cb_lane (by omega) (by norm_num) g1_cm_bd k; rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.1 d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.2 d) (Nat.pow_le_pow_right (by omega) (by omega))) SG1_l1 (by positivity) sp_A_1_phi_4 (fun k hk t ht hle => by dsimp [SG1] at hk; omega) (fun k hk t ht hle => by dsimp [SG1] at hk; omega) sp_A_1_conv_4 (j - 282) (by omega)
  rw [hjt] at hc; exact hc.trans (by push_cast; norm_num)
theorem sp_A_1_sound {j : ℕ} (hj1 : 282 ≤ j) (hj2 : j < 8192) {u : ℝ} (hu : |u| ≤ 1) :
    |SG1.spatial ((j : ℝ) / 512 + u / (2 * 512)) -
      ∑ p ∈ range (4 + 1), (laneInt 80 (sp_A_1_BpFn p) (sp_A_1_BmFn p) (j - 282) : ℝ) / 2 ^ 64 * u ^ p| ≤ ((2466881703 : ℝ) / 1000000000000000000) := by
  have hBp_all : ∀ p ≤ 4, |(laneInt 80 (sp_A_1_BpFn p) (sp_A_1_BmFn p) (j - 282) : ℝ) / 2 ^ 64 - ∑ k ∈ range SG1.len, SG1.cR k * ((if ((((j : ℕ) : ℤ) - ((k * 256 : ℕ) : ℤ)).natAbs) ≤ 2034 then gtc SG1.aR (1 / (2 * 512)) p (((((j : ℕ) : ℤ) - ((k * 256 : ℕ) : ℤ) : ℤ) : ℝ) / 512) else 0) + (if j + k * 256 ≤ 2034 then gtc SG1.aR (1 / (2 * 512)) p (((j + k * 256 : ℕ) : ℝ) / 512) else 0))| ≤ (fun p => match p with | 0 => (((864337607 : ℝ) / 1000000000000000000)) | 1 => (((21468881 : ℝ) / 2000000000000000000)) | 2 => (((13372039 : ℝ) / 200000000000000000000)) | 3 => (((285625189 : ℝ) / 1000000000000000000000000)) | 4 => (((66644841 : ℝ) / 20000000000000000000000000)) | _ => 0) p := by
    intro p hp; match p with
    | 0 => exact sp_A_1_Bp_0_sound hj1 hj2
    | 1 => exact sp_A_1_Bp_1_sound hj1 hj2
    | 2 => exact sp_A_1_Bp_2_sound hj1 hj2
    | 3 => exact sp_A_1_Bp_3_sound hj1 hj2
    | 4 => exact sp_A_1_Bp_4_sound hj1 hj2
    | _ + 5 => omega
  have hpi := pi_bounds
  have hgt := group_spatial_taylor (G := SG1) (Q := 512) (stride := 256) (D := 2034) (m := 4) (η := 1 / (2 * 512)) (A := ((121923 : ℝ) / 10000000)) (B := ((149819 : ℝ) / 100000000000)) rfl (by omega) (by omega) (by norm_num [SG1]) (by positivity) (by norm_num) (by simp only [SG1, SGroup.aR]; push_cast; linarith only [hpi.2]) (by simp only [SG1, SGroup.aR]; push_cast; linarith only [hpi.2]) SG1_l1 hBp_all hu
  have hec : ecoef ((121923 : ℝ) / 10000000) ((149819 : ℝ) / 100000000000) (4 + 1) ≤ ((27113979 : ℝ) / 10000000000000000000) := by
    simpa using ecoef_le_of_rat ((121923 : ℚ) / 10000000) ((149819 : ℚ) / 100000000000) ((27113979 : ℚ) / 10000000000000000000) (4 + 1) (by decide +kernel)
  have ht := exp_pi_le (by omega : 0 < 2097152) (by positivity : 0 < 10000000000000000) c_sp_A_1_tail
  have ht' : Real.exp (-π * SG1.aR * ((2034 + 1 : ℝ) / 512 - 1 / (2 * 512)) ^ 2) ≤ ((253809 : ℝ) / 10000000000000000) := by
    push_cast at ht
    rw [show -π * SG1.aR * ((2034 + 1 : ℝ) / 512 - 1 / (2 * 512)) ^ 2 = π * ((((-16556761) : ℝ) / 2097152)) by simp [SG1, SGroup.aR]; ring]
    exact ht
  rw [show u / (2 * (512 : ℝ)) = 1 / (2 * 512) * u by ring]
  refine hgt.trans ?_
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  push_cast; linarith only [hec, ht']

end SignUnc.Swar
