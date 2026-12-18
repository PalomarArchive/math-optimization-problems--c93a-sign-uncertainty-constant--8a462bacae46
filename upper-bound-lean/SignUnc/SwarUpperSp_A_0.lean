module

public import SignUnc.SwarUpperBase
public import SUCert.SwarSp_A_0
import SignUnc.SwarUpperFt_A_4

@[expose] public section

namespace SignUnc.Swar

open Finset BigOperators Real SignUnc SignUnc.Chk Ival.Ball

private lemma gtc_eq_base (a QR : ℝ) (p d : ℕ) :
    Real.exp (-π * a * ((d : ℝ) / QR) ^ 2) *
      ecoef (((0 + (d : ℤ) : ℤ) : ℝ) * (-2 * π * a * (1 / (2 * QR)) / QR)) (-π * a * (1 / (2 * QR)) ^ 2) p =
    gtc a (1 / (2 * QR)) p ((d : ℝ) / QR) := by
  unfold gtc; refine congrArg _ (congrArg (fun x => ecoef x _ _) ?_); push_cast; ring

noncomputable def sp_A_0_BpFn : ℕ → ℕ | 0 => sp_A_0_Bp_0 | 1 => sp_A_0_Bp_1 | 2 => sp_A_0_Bp_2 | 3 => sp_A_0_Bp_3 | 4 => sp_A_0_Bp_4 | _ => 0
noncomputable def sp_A_0_BmFn : ℕ → ℕ | 0 => sp_A_0_Bm_0 | 1 => sp_A_0_Bm_1 | 2 => sp_A_0_Bm_2 | 3 => sp_A_0_Bm_3 | 4 => sp_A_0_Bm_4 | _ => 0
lemma sp_A_0_B_bd (p t : ℕ) : lane 80 (sp_A_0_BpFn p) t < 2 ^ 74 ∧ lane 80 (sp_A_0_BmFn p) t < 2 ^ 74 := by
  match p with
  | 0 => have h := sp_A_0_pbd_0; simp only [Bool.and_eq_true] at h; exact ⟨lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.1.2 t) (Nat.pow_le_pow_right (by omega) (by omega)), lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.2 t) (Nat.pow_le_pow_right (by omega) (by omega))⟩
  | 1 => have h := sp_A_0_pbd_1; simp only [Bool.and_eq_true] at h; exact ⟨lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.1.2 t) (Nat.pow_le_pow_right (by omega) (by omega)), lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.2 t) (Nat.pow_le_pow_right (by omega) (by omega))⟩
  | 2 => have h := sp_A_0_pbd_2; simp only [Bool.and_eq_true] at h; exact ⟨lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.1.2 t) (Nat.pow_le_pow_right (by omega) (by omega)), lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.2 t) (Nat.pow_le_pow_right (by omega) (by omega))⟩
  | 3 => have h := sp_A_0_pbd_3; simp only [Bool.and_eq_true] at h; exact ⟨lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.1.2 t) (Nat.pow_le_pow_right (by omega) (by omega)), lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.2 t) (Nat.pow_le_pow_right (by omega) (by omega))⟩
  | 4 => have h := sp_A_0_pbd_4; simp only [Bool.and_eq_true] at h; exact ⟨lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.1.2 t) (Nat.pow_le_pow_right (by omega) (by omega)), lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.2 t) (Nat.pow_le_pow_right (by omega) (by omega))⟩
  | _ + 5 => simp [sp_A_0_BpFn, sp_A_0_BmFn, lane_zero]
lemma sp_A_0_phi0_sound : ∀ d ≤ 2853, |(lane 80 sp_A_0_phip_0 d : ℝ) / 2 ^ 64 - Real.exp (-π * SG0.aR * ((d : ℝ) / 512) ^ 2)| ≤ ((150050987 : ℝ) / 5000000000000000000) := by
  have hrec := sp_A_0_rec; simp only [Bool.and_eq_true, beq_iff_eq] at hrec
  have hd0 := exp_pi_near (by omega : 0 < 1048576) c_sp_A_0_d0
  have hw := exp_pi_near (by omega : 0 < 524288) c_sp_A_0_w
  have hdw := checkScaleConstW_of_forall 80 80 18446633539075844480 0 64 36893488147419103232 2853 _ 0 _ 0 (fun j hj => by simpa using checkScaleConstChk_sound 256 80 80 18446633539075844480 0 64 36893488147419103232 12 0 2853 _ 0 _ 0 hrec.1.2 j (by omega) (by omega))
  have hew := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 2853 _ 0 _ 0 _ 0 (fun j hj => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 12 0 2853 _ 0 _ 0 _ 0 hrec.2 j (by omega) (by omega))
  have her := exp_rec_cert_sound (W := 80) (P := 64) (N := 2853) (tol := 36893488147419103232) (c := SG0.aR) (y0 := 0) (Δ := 1 / 512) (e0 := 16 / 2 ^ 64) (ew := 16 / 2 ^ 64) (by norm_num [SG0, SGroup.aR]) (by norm_num) (by norm_num) (by positivity) (by positivity) (by rw [hrec.1.1.1]; norm_num) (by rw [hrec.1.1.2]; convert hd0 using 3; simp [SG0, SGroup.aR]; ring) (by convert hw using 3; simp [SG0, SGroup.aR]; ring) hdw hew (by norm_num) (by norm_num)
  intro d hd; have h := her d hd; rw [zero_add, show (d : ℝ) * (1 / 512) = (d : ℝ) / 512 by ring] at h
  exact h.trans (by (have hdR : (d : ℝ) ≤ 2853 := by exact_mod_cast hd); push_cast; linarith only [hdR])
private lemma sp_A_0_al : |(((0 : ℤ) - 55267482437722 : ℤ) : ℝ) / 2 ^ 64 - (-2 * π * SG0.aR * (1 / (2 * 512)) / 512)| ≤ 16 / 2 ^ 64 := by
  have h := pi_mul_near (by omega : 0 < 1048576) c_sp_A_0_al; convert h using 2; simp [SG0, SGroup.aR]; ring
private lemma sp_A_0_tb : |(((0 : ℤ) - 27633741218861 : ℤ) : ℝ) / 2 ^ 64 - 2 * (-π * SG0.aR * (1 / (2 * 512)) ^ 2)| ≤ 16 / 2 ^ 64 := by
  have h := pi_mul_near (by omega : 0 < 2097152) c_sp_A_0_tb; convert h using 2; simp [SG0, SGroup.aR]; ring
private lemma sp_A_0_phi_0 : ∀ d ≤ 2853, |(laneInt 80 sp_A_0_phip_0 sp_A_0_phim_0 d : ℝ) / 2 ^ 64 - gtc SG0.aR (1 / (2 * 512)) 0 ((d : ℝ) / 512)| ≤ ((150050987 : ℝ) / 5000000000000000000) := fun d hd => by
  simpa [gtc, sp_A_0_phim_0, laneInt, lane_zero] using sp_A_0_phi0_sound d hd
private lemma sp_A_0_phi_1 : ∀ d ≤ 2853, |(laneInt 80 sp_A_0_phip_1 sp_A_0_phim_1 d : ℝ) / 2 ^ 64 - gtc SG0.aR (1 / (2 * 512)) 1 ((d : ℝ) / 512)| ≤ ((65367223 : ℝ) / 250000000000000000000) := fun d hd => by
  have hpbd0 := sp_A_0_pbd_0; simp only [Bool.and_eq_true] at hpbd0
  have hes1 := checkEserStream_of_forall 80 64 1 36893488147419103232 0 55267482437722 0 0 2854 0 0 0 sp_A_0_phip_0 0 sp_A_0_phip_1 sp_A_0_phim_1 (fun k hk => by simpa using checkEserChk_sound 256 80 64 1 36893488147419103232 0 55267482437722 0 0 12 0 2854 0 0 0 _ _ _ _ sp_A_0_eser_1 k (by omega) (by omega))
  have hm := mul_idx_scale_sound (by omega : 0 < 1) hes1 sp_A_0_al (u := fun k => gtc SG0.aR (1 / (2 * 512)) 0 ((k : ℝ) / 512)) (δu := ((150050987 : ℝ) / 5000000000000000000)) (Mu := (2 : ℝ) ^ 65 / 2 ^ 64 + ((150050987 : ℝ) / 5000000000000000000)) (fun k hk => by simpa [sp_A_0_phim_0] using sp_A_0_phi_0 k (by omega)) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hpbd0.1.1.1 hpbd0.1.1.2 (sp_A_0_phi_0 k (by omega))) (by positivity) (by positivity) d (by omega)
  rw [show gtc SG0.aR (1 / (2 * 512)) 1 ((d : ℝ) / 512) = ((0 + (d : ℤ) : ℤ) : ℝ) * (-2 * π * SG0.aR * (1 / (2 * 512)) / 512) * gtc SG0.aR (1 / (2 * 512)) 0 ((d : ℝ) / 512) / (1 : ℕ) by simp [gtc]; ring]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)]
  have hdR : (d : ℝ) ≤ 2853 := by exact_mod_cast hd
  norm_num; linarith only [hdR]
private lemma sp_A_0_phi_2 : ∀ d ≤ 2853, |(laneInt 80 sp_A_0_phip_2 sp_A_0_phim_2 d : ℝ) / 2 ^ 64 - gtc SG0.aR (1 / (2 * 512)) 2 ((d : ℝ) / 512)| ≤ ((114212019 : ℝ) / 100000000000000000000000) := fun d hd => by
  have hp0 := sp_A_0_pbd_0; have hp1 := sp_A_0_pbd_1; simp only [Bool.and_eq_true] at hp0 hp1
  have hes := checkEserStream_of_forall 80 64 2 55340232221128654848 0 55267482437722 0 27633741218861 2854 0 sp_A_0_phip_0 sp_A_0_phim_0 sp_A_0_phip_1 sp_A_0_phim_1 sp_A_0_phip_2 sp_A_0_phim_2 (fun k hk => by simpa using checkEserChk_sound 256 80 64 2 55340232221128654848 0 55267482437722 0 27633741218861 12 0 2854 0 _ _ _ _ _ _ sp_A_0_eser_2 k (by omega) (by omega))
  have hm := eser_step_sound (p := 0) hes sp_A_0_al sp_A_0_tb (base := fun k => Real.exp (-π * SG0.aR * ((k : ℝ) / 512) ^ 2)) (δ0 := ((150050987 : ℝ) / 5000000000000000000)) (δ1 := ((65367223 : ℝ) / 250000000000000000000)) (M0 := (2 : ℝ) ^ 65 / 2 ^ 64 + ((150050987 : ℝ) / 5000000000000000000)) (M1 := (2 : ℝ) ^ 54 / 2 ^ 64 + ((65367223 : ℝ) / 250000000000000000000)) (fun k hk => by rw [gtc_eq_base]; exact sp_A_0_phi_0 k (by omega)) (fun k hk => by rw [gtc_eq_base]; exact sp_A_0_phi_1 k (by omega)) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp0.1.1.1 hp0.1.1.2 (by rw [gtc_eq_base]; exact sp_A_0_phi_0 k (by omega))) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp1.1.1.1 hp1.1.1.2 (by rw [gtc_eq_base]; exact sp_A_0_phi_1 k (by omega))) (by positivity) (by positivity) (by positivity) (by positivity) d (by omega)
  rw [← gtc_eq_base SG0.aR 512 2 d]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)]
  have hdR : (d : ℝ) ≤ 2853 := by exact_mod_cast hd
  norm_num; linarith only [hdR]
private lemma sp_A_0_phi_3 : ∀ d ≤ 2853, |(laneInt 80 sp_A_0_phip_3 sp_A_0_phim_3 d : ℝ) / 2 ^ 64 - gtc SG0.aR (1 / (2 * 512)) 3 ((d : ℝ) / 512)| ≤ ((21500169 : ℝ) / 6250000000000000000000000) := fun d hd => by
  have hp0 := sp_A_0_pbd_1; have hp1 := sp_A_0_pbd_2; simp only [Bool.and_eq_true] at hp0 hp1
  have hes := checkEserStream_of_forall 80 64 3 55340232221128654848 0 55267482437722 0 27633741218861 2854 0 sp_A_0_phip_1 sp_A_0_phim_1 sp_A_0_phip_2 sp_A_0_phim_2 sp_A_0_phip_3 sp_A_0_phim_3 (fun k hk => by simpa using checkEserChk_sound 256 80 64 3 55340232221128654848 0 55267482437722 0 27633741218861 12 0 2854 0 _ _ _ _ _ _ sp_A_0_eser_3 k (by omega) (by omega))
  have hm := eser_step_sound (p := 1) hes sp_A_0_al sp_A_0_tb (base := fun k => Real.exp (-π * SG0.aR * ((k : ℝ) / 512) ^ 2)) (δ0 := ((65367223 : ℝ) / 250000000000000000000)) (δ1 := ((114212019 : ℝ) / 100000000000000000000000)) (M0 := (2 : ℝ) ^ 54 / 2 ^ 64 + ((65367223 : ℝ) / 250000000000000000000)) (M1 := (2 : ℝ) ^ 44 / 2 ^ 64 + ((114212019 : ℝ) / 100000000000000000000000)) (fun k hk => by rw [gtc_eq_base]; exact sp_A_0_phi_1 k (by omega)) (fun k hk => by rw [gtc_eq_base]; exact sp_A_0_phi_2 k (by omega)) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp0.1.1.1 hp0.1.1.2 (by rw [gtc_eq_base]; exact sp_A_0_phi_1 k (by omega))) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp1.1.1.1 hp1.1.1.2 (by rw [gtc_eq_base]; exact sp_A_0_phi_2 k (by omega))) (by positivity) (by positivity) (by positivity) (by positivity) d (by omega)
  rw [← gtc_eq_base SG0.aR 512 3 d]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)]
  have hdR : (d : ℝ) ≤ 2853 := by exact_mod_cast hd
  norm_num; linarith only [hdR]
private lemma sp_A_0_phi_4 : ∀ d ≤ 2853, |(laneInt 80 sp_A_0_phip_4 sp_A_0_phim_4 d : ℝ) / 2 ^ 64 - gtc SG0.aR (1 / (2 * 512)) 4 ((d : ℝ) / 512)| ≤ ((242184649 : ℝ) / 5000000000000000000000000000) := fun d hd => by
  have hp0 := sp_A_0_pbd_2; have hp1 := sp_A_0_pbd_3; simp only [Bool.and_eq_true] at hp0 hp1
  have hes := checkEserStream_of_forall 80 64 4 55340232221128654848 0 55267482437722 0 27633741218861 2854 0 sp_A_0_phip_2 sp_A_0_phim_2 sp_A_0_phip_3 sp_A_0_phim_3 sp_A_0_phip_4 sp_A_0_phim_4 (fun k hk => by simpa using checkEserChk_sound 256 80 64 4 55340232221128654848 0 55267482437722 0 27633741218861 12 0 2854 0 _ _ _ _ _ _ sp_A_0_eser_4 k (by omega) (by omega))
  have hm := eser_step_sound (p := 2) hes sp_A_0_al sp_A_0_tb (base := fun k => Real.exp (-π * SG0.aR * ((k : ℝ) / 512) ^ 2)) (δ0 := ((114212019 : ℝ) / 100000000000000000000000)) (δ1 := ((21500169 : ℝ) / 6250000000000000000000000)) (M0 := (2 : ℝ) ^ 44 / 2 ^ 64 + ((114212019 : ℝ) / 100000000000000000000000)) (M1 := (2 : ℝ) ^ 33 / 2 ^ 64 + ((21500169 : ℝ) / 6250000000000000000000000)) (fun k hk => by rw [gtc_eq_base]; exact sp_A_0_phi_2 k (by omega)) (fun k hk => by rw [gtc_eq_base]; exact sp_A_0_phi_3 k (by omega)) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp0.1.1.1 hp0.1.1.2 (by rw [gtc_eq_base]; exact sp_A_0_phi_2 k (by omega))) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp1.1.1.1 hp1.1.1.2 (by rw [gtc_eq_base]; exact sp_A_0_phi_3 k (by omega))) (by positivity) (by positivity) (by positivity) (by positivity) d (by omega)
  rw [← gtc_eq_base SG0.aR 512 4 d]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)]
  have hdR : (d : ℝ) ≤ 2853 := by exact_mod_cast hd
  norm_num; linarith only [hdR]
private lemma sp_A_0_Bp_0_sound {j : ℕ} (hj1 : 282 ≤ j) (hj2 : j < 8192) :
    |(laneInt 80 sp_A_0_Bp_0 sp_A_0_Bm_0 (j - 282) : ℝ) / 2 ^ 64 - ∑ k ∈ range SG0.len, SG0.cR k * ((if ((((j : ℕ) : ℤ) - ((k * 256 : ℕ) : ℤ)).natAbs) ≤ 2853 then gtc SG0.aR (1 / (2 * 512)) 0 (((((j : ℕ) : ℤ) - ((k * 256 : ℕ) : ℤ) : ℤ) : ℝ) / 512) else 0) + (if j + k * 256 ≤ 2853 then gtc SG0.aR (1 / (2 * 512)) 0 (((j + k * 256 : ℕ) : ℝ) / 512) else 0))| ≤ ((115821663 : ℝ) / 100000000000000000) := by
  have hpbd := sp_A_0_pbd_0; simp only [Bool.and_eq_true] at hpbd
  have hjt : 282 + (j - 282) = j := by omega
  have hc := spatial_conv_sym_sound (G := SG0) (Q := 512) (stride := 256) (mOff := 2560) (mirCnt := 11) (nSub := 44) (D := 2853) (j0 := 282) (lenOut := 7910) (B := 65) (tol := 36893488147419103232) (cs := 256) (chunks := 31) (p := 0) (by omega) (by omega) (by omega) (by norm_num) (by omega) (by dsimp [SG0]; omega) (by norm_num) (by norm_num) (by norm_num) (fun k _ => by have := cb_lane (by omega) (by norm_num) g0_cp_bd k; rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun k _ => by have := cb_lane (by omega) (by norm_num) g0_cm_bd k; rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.1 d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.2 d) (Nat.pow_le_pow_right (by omega) (by omega))) SG0_l1 (by positivity) sp_A_0_phi_0 (fun k hk t ht hle => by dsimp [SG0] at hk; omega) (fun k hk t ht hle => by dsimp [SG0] at hk; omega) sp_A_0_conv_0 (j - 282) (by omega)
  rw [hjt] at hc; exact hc.trans (by push_cast; norm_num)
private lemma sp_A_0_Bp_1_sound {j : ℕ} (hj1 : 282 ≤ j) (hj2 : j < 8192) :
    |(laneInt 80 sp_A_0_Bp_1 sp_A_0_Bm_1 (j - 282) : ℝ) / 2 ^ 64 - ∑ k ∈ range SG0.len, SG0.cR k * ((if ((((j : ℕ) : ℤ) - ((k * 256 : ℕ) : ℤ)).natAbs) ≤ 2853 then gtc SG0.aR (1 / (2 * 512)) 1 (((((j : ℕ) : ℤ) - ((k * 256 : ℕ) : ℤ) : ℤ) : ℝ) / 512) else 0) + (if j + k * 256 ≤ 2853 then gtc SG0.aR (1 / (2 * 512)) 1 (((j + k * 256 : ℕ) : ℝ) / 512) else 0))| ≤ ((100911573 : ℝ) / 10000000000000000000) := by
  have hpbd := sp_A_0_pbd_1; simp only [Bool.and_eq_true] at hpbd
  have hjt : 282 + (j - 282) = j := by omega
  have hc := spatial_conv_sym_sound (G := SG0) (Q := 512) (stride := 256) (mOff := 2560) (mirCnt := 11) (nSub := 44) (D := 2853) (j0 := 282) (lenOut := 7910) (B := 65) (tol := 36893488147419103232) (cs := 256) (chunks := 31) (p := 1) (by omega) (by omega) (by omega) (by norm_num) (by omega) (by dsimp [SG0]; omega) (by norm_num) (by norm_num) (by norm_num) (fun k _ => by have := cb_lane (by omega) (by norm_num) g0_cp_bd k; rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun k _ => by have := cb_lane (by omega) (by norm_num) g0_cm_bd k; rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.1 d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.2 d) (Nat.pow_le_pow_right (by omega) (by omega))) SG0_l1 (by positivity) sp_A_0_phi_1 (fun k hk t ht hle => by dsimp [SG0] at hk; omega) (fun k hk t ht hle => by dsimp [SG0] at hk; omega) sp_A_0_conv_1 (j - 282) (by omega)
  rw [hjt] at hc; exact hc.trans (by push_cast; norm_num)
private lemma sp_A_0_Bp_2_sound {j : ℕ} (hj1 : 282 ≤ j) (hj2 : j < 8192) :
    |(laneInt 80 sp_A_0_Bp_2 sp_A_0_Bm_2 (j - 282) : ℝ) / 2 ^ 64 - ∑ k ∈ range SG0.len, SG0.cR k * ((if ((((j : ℕ) : ℤ) - ((k * 256 : ℕ) : ℤ)).natAbs) ≤ 2853 then gtc SG0.aR (1 / (2 * 512)) 2 (((((j : ℕ) : ℤ) - ((k * 256 : ℕ) : ℤ) : ℤ) : ℝ) / 512) else 0) + (if j + k * 256 ≤ 2853 then gtc SG0.aR (1 / (2 * 512)) 2 (((j + k * 256 : ℕ) : ℝ) / 512) else 0))| ≤ ((220396059 : ℝ) / 5000000000000000000000) := by
  have hpbd := sp_A_0_pbd_2; simp only [Bool.and_eq_true] at hpbd
  have hjt : 282 + (j - 282) = j := by omega
  have hc := spatial_conv_sym_sound (G := SG0) (Q := 512) (stride := 256) (mOff := 2560) (mirCnt := 11) (nSub := 44) (D := 2853) (j0 := 282) (lenOut := 7910) (B := 65) (tol := 36893488147419103232) (cs := 256) (chunks := 31) (p := 2) (by omega) (by omega) (by omega) (by norm_num) (by omega) (by dsimp [SG0]; omega) (by norm_num) (by norm_num) (by norm_num) (fun k _ => by have := cb_lane (by omega) (by norm_num) g0_cp_bd k; rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun k _ => by have := cb_lane (by omega) (by norm_num) g0_cm_bd k; rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.1 d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.2 d) (Nat.pow_le_pow_right (by omega) (by omega))) SG0_l1 (by positivity) sp_A_0_phi_2 (fun k hk t ht hle => by dsimp [SG0] at hk; omega) (fun k hk t ht hle => by dsimp [SG0] at hk; omega) sp_A_0_conv_2 (j - 282) (by omega)
  rw [hjt] at hc; exact hc.trans (by push_cast; norm_num)
private lemma sp_A_0_Bp_3_sound {j : ℕ} (hj1 : 282 ≤ j) (hj2 : j < 8192) :
    |(laneInt 80 sp_A_0_Bp_3 sp_A_0_Bm_3 (j - 282) : ℝ) / 2 ^ 64 - ∑ k ∈ range SG0.len, SG0.cR k * ((if ((((j : ℕ) : ℤ) - ((k * 256 : ℕ) : ℤ)).natAbs) ≤ 2853 then gtc SG0.aR (1 / (2 * 512)) 3 (((((j : ℕ) : ℤ) - ((k * 256 : ℕ) : ℤ) : ℤ) : ℝ) / 512) else 0) + (if j + k * 256 ≤ 2853 then gtc SG0.aR (1 / (2 * 512)) 3 (((j + k * 256 : ℕ) : ℝ) / 512) else 0))| ≤ ((16609147 : ℝ) / 125000000000000000000000) := by
  have hpbd := sp_A_0_pbd_3; simp only [Bool.and_eq_true] at hpbd
  have hjt : 282 + (j - 282) = j := by omega
  have hc := spatial_conv_sym_sound (G := SG0) (Q := 512) (stride := 256) (mOff := 2560) (mirCnt := 11) (nSub := 44) (D := 2853) (j0 := 282) (lenOut := 7910) (B := 65) (tol := 36893488147419103232) (cs := 256) (chunks := 31) (p := 3) (by omega) (by omega) (by omega) (by norm_num) (by omega) (by dsimp [SG0]; omega) (by norm_num) (by norm_num) (by norm_num) (fun k _ => by have := cb_lane (by omega) (by norm_num) g0_cp_bd k; rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun k _ => by have := cb_lane (by omega) (by norm_num) g0_cm_bd k; rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.1 d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.2 d) (Nat.pow_le_pow_right (by omega) (by omega))) SG0_l1 (by positivity) sp_A_0_phi_3 (fun k hk t ht hle => by dsimp [SG0] at hk; omega) (fun k hk t ht hle => by dsimp [SG0] at hk; omega) sp_A_0_conv_3 (j - 282) (by omega)
  rw [hjt] at hc; exact hc.trans (by push_cast; norm_num)
private lemma sp_A_0_Bp_4_sound {j : ℕ} (hj1 : 282 ≤ j) (hj2 : j < 8192) :
    |(laneInt 80 sp_A_0_Bp_4 sp_A_0_Bm_4 (j - 282) : ℝ) / 2 ^ 64 - ∑ k ∈ range SG0.len, SG0.cR k * ((if ((((j : ℕ) : ℤ) - ((k * 256 : ℕ) : ℤ)).natAbs) ≤ 2853 then gtc SG0.aR (1 / (2 * 512)) 4 (((((j : ℕ) : ℤ) - ((k * 256 : ℕ) : ℤ) : ℤ) : ℝ) / 512) else 0) + (if j + k * 256 ≤ 2853 then gtc SG0.aR (1 / (2 * 512)) 4 (((j + k * 256 : ℕ) : ℝ) / 512) else 0))| ≤ ((49445001 : ℝ) / 25000000000000000000000000) := by
  have hpbd := sp_A_0_pbd_4; simp only [Bool.and_eq_true] at hpbd
  have hjt : 282 + (j - 282) = j := by omega
  have hc := spatial_conv_sym_sound (G := SG0) (Q := 512) (stride := 256) (mOff := 2560) (mirCnt := 11) (nSub := 44) (D := 2853) (j0 := 282) (lenOut := 7910) (B := 65) (tol := 36893488147419103232) (cs := 256) (chunks := 31) (p := 4) (by omega) (by omega) (by omega) (by norm_num) (by omega) (by dsimp [SG0]; omega) (by norm_num) (by norm_num) (by norm_num) (fun k _ => by have := cb_lane (by omega) (by norm_num) g0_cp_bd k; rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun k _ => by have := cb_lane (by omega) (by norm_num) g0_cm_bd k; rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.1 d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.2 d) (Nat.pow_le_pow_right (by omega) (by omega))) SG0_l1 (by positivity) sp_A_0_phi_4 (fun k hk t ht hle => by dsimp [SG0] at hk; omega) (fun k hk t ht hle => by dsimp [SG0] at hk; omega) sp_A_0_conv_4 (j - 282) (by omega)
  rw [hjt] at hc; exact hc.trans (by push_cast; norm_num)
theorem sp_A_0_sound {j : ℕ} (hj1 : 282 ≤ j) (hj2 : j < 8192) {u : ℝ} (hu : |u| ≤ 1) :
    |SG0.spatial ((j : ℝ) / 512 + u / (2 * 512)) -
      ∑ p ∈ range (4 + 1), (laneInt 80 (sp_A_0_BpFn p) (sp_A_0_BmFn p) (j - 282) : ℝ) / 2 ^ 64 * u ^ p| ≤ ((2658061989 : ℝ) / 1000000000000000000) := by
  have hBp_all : ∀ p ≤ 4, |(laneInt 80 (sp_A_0_BpFn p) (sp_A_0_BmFn p) (j - 282) : ℝ) / 2 ^ 64 - ∑ k ∈ range SG0.len, SG0.cR k * ((if ((((j : ℕ) : ℤ) - ((k * 256 : ℕ) : ℤ)).natAbs) ≤ 2853 then gtc SG0.aR (1 / (2 * 512)) p (((((j : ℕ) : ℤ) - ((k * 256 : ℕ) : ℤ) : ℤ) : ℝ) / 512) else 0) + (if j + k * 256 ≤ 2853 then gtc SG0.aR (1 / (2 * 512)) p (((j + k * 256 : ℕ) : ℝ) / 512) else 0))| ≤ (fun p => match p with | 0 => (((115821663 : ℝ) / 100000000000000000)) | 1 => (((100911573 : ℝ) / 10000000000000000000)) | 2 => (((220396059 : ℝ) / 5000000000000000000000)) | 3 => (((16609147 : ℝ) / 125000000000000000000000)) | 4 => (((49445001 : ℝ) / 25000000000000000000000000)) | _ => 0) p := by
    intro p hp; match p with
    | 0 => exact sp_A_0_Bp_0_sound hj1 hj2
    | 1 => exact sp_A_0_Bp_1_sound hj1 hj2
    | 2 => exact sp_A_0_Bp_2_sound hj1 hj2
    | 3 => exact sp_A_0_Bp_3_sound hj1 hj2
    | 4 => exact sp_A_0_Bp_4_sound hj1 hj2
    | _ + 5 => omega
  have hpi := pi_bounds
  have hgt := group_spatial_taylor (G := SG0) (Q := 512) (stride := 256) (D := 2853) (m := 4) (η := 1 / (2 * 512)) (A := ((213753 : ℝ) / 25000000)) (B := ((74909 : ℝ) / 100000000000)) rfl (by omega) (by omega) (by norm_num [SG0]) (by positivity) (by norm_num) (by simp only [SG0, SGroup.aR]; push_cast; linarith only [hpi.2]) (by simp only [SG0, SGroup.aR]; push_cast; linarith only [hpi.2]) SG0_l1 hBp_all hu
  have hec : ecoef ((213753 : ℝ) / 25000000) ((74909 : ℝ) / 100000000000) (4 + 1) ≤ ((46122067 : ℝ) / 100000000000000000000) := by
    simpa using ecoef_le_of_rat ((213753 : ℚ) / 25000000) ((74909 : ℚ) / 100000000000) ((46122067 : ℚ) / 100000000000000000000) (4 + 1) (by decide +kernel)
  have ht := exp_pi_le (by omega : 0 < 4194304) (by positivity : 0 < 5000000000000000) c_sp_A_0_tail
  have ht' : Real.exp (-π * SG0.aR * ((2853 + 1 : ℝ) / 512 - 1 / (2 * 512)) ^ 2) ≤ ((190691 : ℝ) / 5000000000000000) := by
    push_cast at ht
    rw [show -π * SG0.aR * ((2853 + 1 : ℝ) / 512 - 1 / (2 * 512)) ^ 2 = π * ((((-32569849) : ℝ) / 4194304)) by simp [SG0, SGroup.aR]; ring]
    exact ht
  rw [show u / (2 * (512 : ℝ)) = 1 / (2 * 512) * u by ring]
  refine hgt.trans ?_
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  push_cast; linarith only [hec, ht']

end SignUnc.Swar
