module

public import SignUnc.SwarUpperBase
public import SUCert.SwarSp_C_1
import SignUnc.SwarUpperSp_B_1

@[expose] public section

namespace SignUnc.Swar

open Finset BigOperators Real SignUnc SignUnc.Chk Ival.Ball

private lemma gtc_eq_base (a QR : ℝ) (p d : ℕ) :
    Real.exp (-π * a * ((d : ℝ) / QR) ^ 2) *
      ecoef (((0 + (d : ℤ) : ℤ) : ℝ) * (-2 * π * a * (1 / (2 * QR)) / QR)) (-π * a * (1 / (2 * QR)) ^ 2) p =
    gtc a (1 / (2 * QR)) p ((d : ℝ) / QR) := by
  unfold gtc; refine congrArg _ (congrArg (fun x => ecoef x _ _) ?_); push_cast; ring

noncomputable def sp_C_1_BpFn : ℕ → ℕ | 0 => sp_C_1_Bp_0 | 1 => sp_C_1_Bp_1 | 2 => sp_C_1_Bp_2 | 3 => sp_C_1_Bp_3 | 4 => sp_C_1_Bp_4 | 5 => sp_C_1_Bp_5 | 6 => sp_C_1_Bp_6 | 7 => sp_C_1_Bp_7 | 8 => sp_C_1_Bp_8 | _ => 0
noncomputable def sp_C_1_BmFn : ℕ → ℕ | 0 => sp_C_1_Bm_0 | 1 => sp_C_1_Bm_1 | 2 => sp_C_1_Bm_2 | 3 => sp_C_1_Bm_3 | 4 => sp_C_1_Bm_4 | 5 => sp_C_1_Bm_5 | 6 => sp_C_1_Bm_6 | 7 => sp_C_1_Bm_7 | 8 => sp_C_1_Bm_8 | _ => 0
lemma sp_C_1_B_bd (p t : ℕ) : lane 80 (sp_C_1_BpFn p) t < 2 ^ 74 ∧ lane 80 (sp_C_1_BmFn p) t < 2 ^ 74 := by
  match p with
  | 0 => have h := sp_C_1_pbd_0; simp only [Bool.and_eq_true] at h; exact ⟨lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.1.2 t) (Nat.pow_le_pow_right (by omega) (by omega)), lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.2 t) (Nat.pow_le_pow_right (by omega) (by omega))⟩
  | 1 => have h := sp_C_1_pbd_1; simp only [Bool.and_eq_true] at h; exact ⟨lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.1.2 t) (Nat.pow_le_pow_right (by omega) (by omega)), lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.2 t) (Nat.pow_le_pow_right (by omega) (by omega))⟩
  | 2 => have h := sp_C_1_pbd_2; simp only [Bool.and_eq_true] at h; exact ⟨lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.1.2 t) (Nat.pow_le_pow_right (by omega) (by omega)), lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.2 t) (Nat.pow_le_pow_right (by omega) (by omega))⟩
  | 3 => have h := sp_C_1_pbd_3; simp only [Bool.and_eq_true] at h; exact ⟨lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.1.2 t) (Nat.pow_le_pow_right (by omega) (by omega)), lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.2 t) (Nat.pow_le_pow_right (by omega) (by omega))⟩
  | 4 => have h := sp_C_1_pbd_4; simp only [Bool.and_eq_true] at h; exact ⟨lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.1.2 t) (Nat.pow_le_pow_right (by omega) (by omega)), lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.2 t) (Nat.pow_le_pow_right (by omega) (by omega))⟩
  | 5 => have h := sp_C_1_pbd_5; simp only [Bool.and_eq_true] at h; exact ⟨lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.1.2 t) (Nat.pow_le_pow_right (by omega) (by omega)), lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.2 t) (Nat.pow_le_pow_right (by omega) (by omega))⟩
  | 6 => have h := sp_C_1_pbd_6; simp only [Bool.and_eq_true] at h; exact ⟨lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.1.2 t) (Nat.pow_le_pow_right (by omega) (by omega)), lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.2 t) (Nat.pow_le_pow_right (by omega) (by omega))⟩
  | 7 => have h := sp_C_1_pbd_7; simp only [Bool.and_eq_true] at h; exact ⟨lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.1.2 t) (Nat.pow_le_pow_right (by omega) (by omega)), lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.2 t) (Nat.pow_le_pow_right (by omega) (by omega))⟩
  | 8 => have h := sp_C_1_pbd_8; simp only [Bool.and_eq_true] at h; exact ⟨lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.1.2 t) (Nat.pow_le_pow_right (by omega) (by omega)), lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.2 t) (Nat.pow_le_pow_right (by omega) (by omega))⟩
  | _ + 9 => simp [sp_C_1_BpFn, sp_C_1_BmFn, lane_zero]
private lemma sp_C_1_phi0_sound : ∀ d ≤ 128, |(lane 80 sp_C_1_phip_0 d : ℝ) / 2 ^ 64 - Real.exp (-π * SG1.aR * ((d : ℝ) / 32) ^ 2)| ≤ ((606329223 : ℝ) / 10000000000000000000000) := by
  have hrec := sp_C_1_rec; simp only [Bool.and_eq_true, beq_iff_eq] at hrec
  have hd0 := exp_pi_near (by omega : 0 < 2048) c_sp_C_1_d0
  have hw := exp_pi_near (by omega : 0 < 1024) c_sp_C_1_w
  have hdw := checkScaleConstW_of_forall 80 80 18390236896939151057 0 64 36893488147419103232 128 _ 0 _ 0 (fun j hj => by simpa using checkScaleConstChk_sound 256 80 80 18390236896939151057 0 64 36893488147419103232 1 0 128 _ 0 _ 0 hrec.1.2 j (by omega) (by omega))
  have hew := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 128 _ 0 _ 0 _ 0 (fun j hj => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 1 0 128 _ 0 _ 0 _ 0 hrec.2 j (by omega) (by omega))
  have her := exp_rec_cert_sound (W := 80) (P := 64) (N := 128) (tol := 36893488147419103232) (c := SG1.aR) (y0 := 0) (Δ := 1 / 32) (e0 := 16 / 2 ^ 64) (ew := 16 / 2 ^ 64) (by norm_num [SG1, SGroup.aR]) (by norm_num) (by norm_num) (by positivity) (by positivity) (by rw [hrec.1.1.1]; norm_num) (by rw [hrec.1.1.2]; convert hd0 using 3; simp [SG1, SGroup.aR]; ring) (by convert hw using 3; simp [SG1, SGroup.aR]; ring) hdw hew (by norm_num) (by norm_num)
  intro d hd; have h := her d hd; rw [zero_add, show (d : ℝ) * (1 / 32) = (d : ℝ) / 32 by ring] at h
  exact h.trans (by (have hdR : (d : ℝ) ≤ 128 := by exact_mod_cast hd); push_cast; linarith only [hdR])
private lemma sp_C_1_al : |(((0 : ℤ) - 28296951008113761 : ℤ) : ℝ) / 2 ^ 64 - (-2 * π * SG1.aR * (1 / (2 * 32)) / 32)| ≤ 16 / 2 ^ 64 := by
  have h := pi_mul_near (by omega : 0 < 2048) c_sp_C_1_al; convert h using 2; simp [SG1, SGroup.aR]; ring
private lemma sp_C_1_tb : |(((0 : ℤ) - 14148475504056881 : ℤ) : ℝ) / 2 ^ 64 - 2 * (-π * SG1.aR * (1 / (2 * 32)) ^ 2)| ≤ 16 / 2 ^ 64 := by
  have h := pi_mul_near (by omega : 0 < 4096) c_sp_C_1_tb; convert h using 2; simp [SG1, SGroup.aR]; ring
private lemma sp_C_1_phi_0 : ∀ d ≤ 128, |(laneInt 80 sp_C_1_phip_0 sp_C_1_phim_0 d : ℝ) / 2 ^ 64 - gtc SG1.aR (1 / (2 * 32)) 0 ((d : ℝ) / 32)| ≤ ((606329223 : ℝ) / 10000000000000000000000) := fun d hd => by
  simpa [gtc, sp_C_1_phim_0, laneInt, lane_zero] using sp_C_1_phi0_sound d hd
private lemma sp_C_1_phi_1 : ∀ d ≤ 128, |(laneInt 80 sp_C_1_phip_1 sp_C_1_phim_1 d : ℝ) / 2 ^ 64 - gtc SG1.aR (1 / (2 * 32)) 1 ((d : ℝ) / 32)| ≤ ((24254799 : ℝ) / 2000000000000000000000) := fun d hd => by
  have hpbd0 := sp_C_1_pbd_0; simp only [Bool.and_eq_true] at hpbd0
  have hes1 := checkEserStream_of_forall 80 64 1 36893488147419103232 0 28296951008113761 0 0 129 0 0 0 sp_C_1_phip_0 0 sp_C_1_phip_1 sp_C_1_phim_1 (fun k hk => by simpa using checkEserChk_sound 256 80 64 1 36893488147419103232 0 28296951008113761 0 0 1 0 129 0 0 0 _ _ _ _ sp_C_1_eser_1 k (by omega) (by omega))
  have hm := mul_idx_scale_sound (by omega : 0 < 1) hes1 sp_C_1_al (u := fun k => gtc SG1.aR (1 / (2 * 32)) 0 ((k : ℝ) / 32)) (δu := ((606329223 : ℝ) / 10000000000000000000000)) (Mu := (2 : ℝ) ^ 65 / 2 ^ 64 + ((606329223 : ℝ) / 10000000000000000000000)) (fun k hk => by simpa [sp_C_1_phim_0] using sp_C_1_phi_0 k (by omega)) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hpbd0.1.1.1 hpbd0.1.1.2 (sp_C_1_phi_0 k (by omega))) (by positivity) (by positivity) d (by omega)
  rw [show gtc SG1.aR (1 / (2 * 32)) 1 ((d : ℝ) / 32) = ((0 + (d : ℤ) : ℤ) : ℝ) * (-2 * π * SG1.aR * (1 / (2 * 32)) / 32) * gtc SG1.aR (1 / (2 * 32)) 0 ((d : ℝ) / 32) / (1 : ℕ) by simp [gtc]; ring]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)]
  have hdR : (d : ℝ) ≤ 128 := by exact_mod_cast hd
  norm_num; linarith only [hdR]
private lemma sp_C_1_phi_2 : ∀ d ≤ 128, |(laneInt 80 sp_C_1_phip_2 sp_C_1_phim_2 d : ℝ) / 2 ^ 64 - gtc SG1.aR (1 / (2 * 32)) 2 ((d : ℝ) / 32)| ≤ ((2433081 : ℝ) / 2000000000000000000000) := fun d hd => by
  have hp0 := sp_C_1_pbd_0; have hp1 := sp_C_1_pbd_1; simp only [Bool.and_eq_true] at hp0 hp1
  have hes := checkEserStream_of_forall 80 64 2 55340232221128654848 0 28296951008113761 0 14148475504056881 129 0 sp_C_1_phip_0 sp_C_1_phim_0 sp_C_1_phip_1 sp_C_1_phim_1 sp_C_1_phip_2 sp_C_1_phim_2 (fun k hk => by simpa using checkEserChk_sound 256 80 64 2 55340232221128654848 0 28296951008113761 0 14148475504056881 1 0 129 0 _ _ _ _ _ _ sp_C_1_eser_2 k (by omega) (by omega))
  have hm := eser_step_sound (p := 0) hes sp_C_1_al sp_C_1_tb (base := fun k => Real.exp (-π * SG1.aR * ((k : ℝ) / 32) ^ 2)) (δ0 := ((606329223 : ℝ) / 10000000000000000000000)) (δ1 := ((24254799 : ℝ) / 2000000000000000000000)) (M0 := (2 : ℝ) ^ 65 / 2 ^ 64 + ((606329223 : ℝ) / 10000000000000000000000)) (M1 := (2 : ℝ) ^ 59 / 2 ^ 64 + ((24254799 : ℝ) / 2000000000000000000000)) (fun k hk => by rw [gtc_eq_base]; exact sp_C_1_phi_0 k (by omega)) (fun k hk => by rw [gtc_eq_base]; exact sp_C_1_phi_1 k (by omega)) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp0.1.1.1 hp0.1.1.2 (by rw [gtc_eq_base]; exact sp_C_1_phi_0 k (by omega))) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp1.1.1.1 hp1.1.1.2 (by rw [gtc_eq_base]; exact sp_C_1_phi_1 k (by omega))) (by positivity) (by positivity) (by positivity) (by positivity) d (by omega)
  rw [← gtc_eq_base SG1.aR 32 2 d]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)]
  have hdR : (d : ℝ) ≤ 128 := by exact_mod_cast hd
  norm_num; linarith only [hdR]
private lemma sp_C_1_phi_3 : ∀ d ≤ 128, |(laneInt 80 sp_C_1_phip_3 sp_C_1_phim_3 d : ℝ) / 2 ^ 64 - gtc SG1.aR (1 / (2 * 32)) 3 ((d : ℝ) / 32)| ≤ ((828042377 : ℝ) / 10000000000000000000000000) := fun d hd => by
  have hp0 := sp_C_1_pbd_1; have hp1 := sp_C_1_pbd_2; simp only [Bool.and_eq_true] at hp0 hp1
  have hes := checkEserStream_of_forall 80 64 3 55340232221128654848 0 28296951008113761 0 14148475504056881 129 0 sp_C_1_phip_1 sp_C_1_phim_1 sp_C_1_phip_2 sp_C_1_phim_2 sp_C_1_phip_3 sp_C_1_phim_3 (fun k hk => by simpa using checkEserChk_sound 256 80 64 3 55340232221128654848 0 28296951008113761 0 14148475504056881 1 0 129 0 _ _ _ _ _ _ sp_C_1_eser_3 k (by omega) (by omega))
  have hm := eser_step_sound (p := 1) hes sp_C_1_al sp_C_1_tb (base := fun k => Real.exp (-π * SG1.aR * ((k : ℝ) / 32) ^ 2)) (δ0 := ((24254799 : ℝ) / 2000000000000000000000)) (δ1 := ((2433081 : ℝ) / 2000000000000000000000)) (M0 := (2 : ℝ) ^ 59 / 2 ^ 64 + ((24254799 : ℝ) / 2000000000000000000000)) (M1 := (2 : ℝ) ^ 53 / 2 ^ 64 + ((2433081 : ℝ) / 2000000000000000000000)) (fun k hk => by rw [gtc_eq_base]; exact sp_C_1_phi_1 k (by omega)) (fun k hk => by rw [gtc_eq_base]; exact sp_C_1_phi_2 k (by omega)) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp0.1.1.1 hp0.1.1.2 (by rw [gtc_eq_base]; exact sp_C_1_phi_1 k (by omega))) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp1.1.1.1 hp1.1.1.2 (by rw [gtc_eq_base]; exact sp_C_1_phi_2 k (by omega))) (by positivity) (by positivity) (by positivity) (by positivity) d (by omega)
  rw [← gtc_eq_base SG1.aR 32 3 d]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)]
  have hdR : (d : ℝ) ≤ 128 := by exact_mod_cast hd
  norm_num; linarith only [hdR]
private lemma sp_C_1_phi_4 : ∀ d ≤ 128, |(laneInt 80 sp_C_1_phip_4 sp_C_1_phim_4 d : ℝ) / 2 ^ 64 - gtc SG1.aR (1 / (2 * 32)) 4 ((d : ℝ) / 32)| ≤ ((216944373 : ℝ) / 50000000000000000000000000) := fun d hd => by
  have hp0 := sp_C_1_pbd_2; have hp1 := sp_C_1_pbd_3; simp only [Bool.and_eq_true] at hp0 hp1
  have hes := checkEserStream_of_forall 80 64 4 55340232221128654848 0 28296951008113761 0 14148475504056881 129 0 sp_C_1_phip_2 sp_C_1_phim_2 sp_C_1_phip_3 sp_C_1_phim_3 sp_C_1_phip_4 sp_C_1_phim_4 (fun k hk => by simpa using checkEserChk_sound 256 80 64 4 55340232221128654848 0 28296951008113761 0 14148475504056881 1 0 129 0 _ _ _ _ _ _ sp_C_1_eser_4 k (by omega) (by omega))
  have hm := eser_step_sound (p := 2) hes sp_C_1_al sp_C_1_tb (base := fun k => Real.exp (-π * SG1.aR * ((k : ℝ) / 32) ^ 2)) (δ0 := ((2433081 : ℝ) / 2000000000000000000000)) (δ1 := ((828042377 : ℝ) / 10000000000000000000000000)) (M0 := (2 : ℝ) ^ 53 / 2 ^ 64 + ((2433081 : ℝ) / 2000000000000000000000)) (M1 := (2 : ℝ) ^ 47 / 2 ^ 64 + ((828042377 : ℝ) / 10000000000000000000000000)) (fun k hk => by rw [gtc_eq_base]; exact sp_C_1_phi_2 k (by omega)) (fun k hk => by rw [gtc_eq_base]; exact sp_C_1_phi_3 k (by omega)) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp0.1.1.1 hp0.1.1.2 (by rw [gtc_eq_base]; exact sp_C_1_phi_2 k (by omega))) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp1.1.1.1 hp1.1.1.2 (by rw [gtc_eq_base]; exact sp_C_1_phi_3 k (by omega))) (by positivity) (by positivity) (by positivity) (by positivity) d (by omega)
  rw [← gtc_eq_base SG1.aR 32 4 d]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)]
  have hdR : (d : ℝ) ≤ 128 := by exact_mod_cast hd
  norm_num; linarith only [hdR]
private lemma sp_C_1_phi_5 : ∀ d ≤ 128, |(laneInt 80 sp_C_1_phip_5 sp_C_1_phim_5 d : ℝ) / 2 ^ 64 - gtc SG1.aR (1 / (2 * 32)) 5 ((d : ℝ) / 32)| ≤ ((226461781 : ℝ) / 1000000000000000000000000000) := fun d hd => by
  have hp0 := sp_C_1_pbd_3; have hp1 := sp_C_1_pbd_4; simp only [Bool.and_eq_true] at hp0 hp1
  have hes := checkEserStream_of_forall 80 64 5 73786976294838206464 0 28296951008113761 0 14148475504056881 129 0 sp_C_1_phip_3 sp_C_1_phim_3 sp_C_1_phip_4 sp_C_1_phim_4 sp_C_1_phip_5 sp_C_1_phim_5 (fun k hk => by simpa using checkEserChk_sound 256 80 64 5 73786976294838206464 0 28296951008113761 0 14148475504056881 1 0 129 0 _ _ _ _ _ _ sp_C_1_eser_5 k (by omega) (by omega))
  have hm := eser_step_sound (p := 3) hes sp_C_1_al sp_C_1_tb (base := fun k => Real.exp (-π * SG1.aR * ((k : ℝ) / 32) ^ 2)) (δ0 := ((828042377 : ℝ) / 10000000000000000000000000)) (δ1 := ((216944373 : ℝ) / 50000000000000000000000000)) (M0 := (2 : ℝ) ^ 47 / 2 ^ 64 + ((828042377 : ℝ) / 10000000000000000000000000)) (M1 := (2 : ℝ) ^ 41 / 2 ^ 64 + ((216944373 : ℝ) / 50000000000000000000000000)) (fun k hk => by rw [gtc_eq_base]; exact sp_C_1_phi_3 k (by omega)) (fun k hk => by rw [gtc_eq_base]; exact sp_C_1_phi_4 k (by omega)) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp0.1.1.1 hp0.1.1.2 (by rw [gtc_eq_base]; exact sp_C_1_phi_3 k (by omega))) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp1.1.1.1 hp1.1.1.2 (by rw [gtc_eq_base]; exact sp_C_1_phi_4 k (by omega))) (by positivity) (by positivity) (by positivity) (by positivity) d (by omega)
  rw [← gtc_eq_base SG1.aR 32 5 d]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)]
  have hdR : (d : ℝ) ≤ 128 := by exact_mod_cast hd
  norm_num; linarith only [hdR]
private lemma sp_C_1_phi_6 : ∀ d ≤ 128, |(laneInt 80 sp_C_1_phip_6 sp_C_1_phim_6 d : ℝ) / 2 ^ 64 - gtc SG1.aR (1 / (2 * 32)) 6 ((d : ℝ) / 32)| ≤ ((441056989 : ℝ) / 10000000000000000000000000000) := fun d hd => by
  have hp0 := sp_C_1_pbd_4; have hp1 := sp_C_1_pbd_5; simp only [Bool.and_eq_true] at hp0 hp1
  have hes := checkEserStream_of_forall 80 64 6 73786976294838206464 0 28296951008113761 0 14148475504056881 129 0 sp_C_1_phip_4 sp_C_1_phim_4 sp_C_1_phip_5 sp_C_1_phim_5 sp_C_1_phip_6 sp_C_1_phim_6 (fun k hk => by simpa using checkEserChk_sound 256 80 64 6 73786976294838206464 0 28296951008113761 0 14148475504056881 1 0 129 0 _ _ _ _ _ _ sp_C_1_eser_6 k (by omega) (by omega))
  have hm := eser_step_sound (p := 4) hes sp_C_1_al sp_C_1_tb (base := fun k => Real.exp (-π * SG1.aR * ((k : ℝ) / 32) ^ 2)) (δ0 := ((216944373 : ℝ) / 50000000000000000000000000)) (δ1 := ((226461781 : ℝ) / 1000000000000000000000000000)) (M0 := (2 : ℝ) ^ 41 / 2 ^ 64 + ((216944373 : ℝ) / 50000000000000000000000000)) (M1 := (2 : ℝ) ^ 34 / 2 ^ 64 + ((226461781 : ℝ) / 1000000000000000000000000000)) (fun k hk => by rw [gtc_eq_base]; exact sp_C_1_phi_4 k (by omega)) (fun k hk => by rw [gtc_eq_base]; exact sp_C_1_phi_5 k (by omega)) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp0.1.1.1 hp0.1.1.2 (by rw [gtc_eq_base]; exact sp_C_1_phi_4 k (by omega))) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp1.1.1.1 hp1.1.1.2 (by rw [gtc_eq_base]; exact sp_C_1_phi_5 k (by omega))) (by positivity) (by positivity) (by positivity) (by positivity) d (by omega)
  rw [← gtc_eq_base SG1.aR 32 6 d]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)]
  have hdR : (d : ℝ) ≤ 128 := by exact_mod_cast hd
  norm_num; linarith only [hdR]
private lemma sp_C_1_phi_7 : ∀ d ≤ 128, |(laneInt 80 sp_C_1_phip_7 sp_C_1_phim_7 d : ℝ) / 2 ^ 64 - gtc SG1.aR (1 / (2 * 32)) 7 ((d : ℝ) / 32)| ≤ ((399834819 : ℝ) / 10000000000000000000000000000) := fun d hd => by
  have hp0 := sp_C_1_pbd_5; have hp1 := sp_C_1_pbd_6; simp only [Bool.and_eq_true] at hp0 hp1
  have hes := checkEserStream_of_forall 80 64 7 92233720368547758080 0 28296951008113761 0 14148475504056881 129 0 sp_C_1_phip_5 sp_C_1_phim_5 sp_C_1_phip_6 sp_C_1_phim_6 sp_C_1_phip_7 sp_C_1_phim_7 (fun k hk => by simpa using checkEserChk_sound 256 80 64 7 92233720368547758080 0 28296951008113761 0 14148475504056881 1 0 129 0 _ _ _ _ _ _ sp_C_1_eser_7 k (by omega) (by omega))
  have hm := eser_step_sound (p := 5) hes sp_C_1_al sp_C_1_tb (base := fun k => Real.exp (-π * SG1.aR * ((k : ℝ) / 32) ^ 2)) (δ0 := ((226461781 : ℝ) / 1000000000000000000000000000)) (δ1 := ((441056989 : ℝ) / 10000000000000000000000000000)) (M0 := (2 : ℝ) ^ 34 / 2 ^ 64 + ((226461781 : ℝ) / 1000000000000000000000000000)) (M1 := (2 : ℝ) ^ 28 / 2 ^ 64 + ((441056989 : ℝ) / 10000000000000000000000000000)) (fun k hk => by rw [gtc_eq_base]; exact sp_C_1_phi_5 k (by omega)) (fun k hk => by rw [gtc_eq_base]; exact sp_C_1_phi_6 k (by omega)) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp0.1.1.1 hp0.1.1.2 (by rw [gtc_eq_base]; exact sp_C_1_phi_5 k (by omega))) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp1.1.1.1 hp1.1.1.2 (by rw [gtc_eq_base]; exact sp_C_1_phi_6 k (by omega))) (by positivity) (by positivity) (by positivity) (by positivity) d (by omega)
  rw [← gtc_eq_base SG1.aR 32 7 d]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)]
  have hdR : (d : ℝ) ≤ 128 := by exact_mod_cast hd
  norm_num; linarith only [hdR]
private lemma sp_C_1_phi_8 : ∀ d ≤ 128, |(laneInt 80 sp_C_1_phip_8 sp_C_1_phim_8 d : ℝ) / 2 ^ 64 - gtc SG1.aR (1 / (2 * 32)) 8 ((d : ℝ) / 32)| ≤ ((43583611 : ℝ) / 1250000000000000000000000000) := fun d hd => by
  have hp0 := sp_C_1_pbd_6; have hp1 := sp_C_1_pbd_7; simp only [Bool.and_eq_true] at hp0 hp1
  have hes := checkEserStream_of_forall 80 64 8 92233720368547758080 0 28296951008113761 0 14148475504056881 129 0 sp_C_1_phip_6 sp_C_1_phim_6 sp_C_1_phip_7 sp_C_1_phim_7 sp_C_1_phip_8 sp_C_1_phim_8 (fun k hk => by simpa using checkEserChk_sound 256 80 64 8 92233720368547758080 0 28296951008113761 0 14148475504056881 1 0 129 0 _ _ _ _ _ _ sp_C_1_eser_8 k (by omega) (by omega))
  have hm := eser_step_sound (p := 6) hes sp_C_1_al sp_C_1_tb (base := fun k => Real.exp (-π * SG1.aR * ((k : ℝ) / 32) ^ 2)) (δ0 := ((441056989 : ℝ) / 10000000000000000000000000000)) (δ1 := ((399834819 : ℝ) / 10000000000000000000000000000)) (M0 := (2 : ℝ) ^ 28 / 2 ^ 64 + ((441056989 : ℝ) / 10000000000000000000000000000)) (M1 := (2 : ℝ) ^ 21 / 2 ^ 64 + ((399834819 : ℝ) / 10000000000000000000000000000)) (fun k hk => by rw [gtc_eq_base]; exact sp_C_1_phi_6 k (by omega)) (fun k hk => by rw [gtc_eq_base]; exact sp_C_1_phi_7 k (by omega)) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp0.1.1.1 hp0.1.1.2 (by rw [gtc_eq_base]; exact sp_C_1_phi_6 k (by omega))) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp1.1.1.1 hp1.1.1.2 (by rw [gtc_eq_base]; exact sp_C_1_phi_7 k (by omega))) (by positivity) (by positivity) (by positivity) (by positivity) d (by omega)
  rw [← gtc_eq_base SG1.aR 32 8 d]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)]
  have hdR : (d : ℝ) ≤ 128 := by exact_mod_cast hd
  norm_num; linarith only [hdR]
private lemma sp_C_1_Bp_0_sound {j : ℕ} (hj1 : 2048 ≤ j) (hj2 : j < 2816) :
    |(laneInt 80 sp_C_1_Bp_0 sp_C_1_Bm_0 (j - 2048) : ℝ) / 2 ^ 64 - ∑ k ∈ range SG1.len, SG1.cR k * ((if ((((j : ℕ) : ℤ) - ((k * 16 : ℕ) : ℤ)).natAbs) ≤ 128 then gtc SG1.aR (1 / (2 * 32)) 0 (((((j : ℕ) : ℤ) - ((k * 16 : ℕ) : ℤ) : ℤ) : ℝ) / 32) else 0) + (if j + k * 16 ≤ 128 then gtc SG1.aR (1 / (2 * 32)) 0 (((j + k * 16 : ℕ) : ℝ) / 32) else 0))| ≤ ((171776631 : ℝ) / 100000000000000000000) := by
  have hpbd := sp_C_1_pbd_0; simp only [Bool.and_eq_true] at hpbd
  have hjt : 2048 + (j - 2048) = j := by omega
  have hc := spatial_conv_nomir_sound (G := SG1) (Q := 32) (stride := 16) (kStart := 120) (nSub := 41) (D := 128) (j0 := 2048) (lenOut := 768) (B := 65) (tol := 36893488147419103232) (cs := 256) (chunks := 3) (p := 0) (by omega) (by omega) (by norm_num) (by dsimp [SG1]; omega) (by norm_num) (by norm_num) (by omega) (by norm_num) (fun k _ => by have := cb_lane (by omega) (by norm_num) g1_cp_bd (120 + k); rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun k _ => by have := cb_lane (by omega) (by norm_num) g1_cm_bd (120 + k); rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.1 d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.2 d) (Nat.pow_le_pow_right (by omega) (by omega))) SG1_l1 (by positivity) sp_C_1_phi_0 (fun k hk => by omega) (fun k hk hkl => by dsimp [SG1] at hkl; omega) sp_C_1_conv_0 (j - 2048) (by omega)
  rw [hjt] at hc; exact hc.trans (by push_cast; norm_num)
private lemma sp_C_1_Bp_1_sound {j : ℕ} (hj1 : 2048 ≤ j) (hj2 : j < 2816) :
    |(laneInt 80 sp_C_1_Bp_1 sp_C_1_Bm_1 (j - 2048) : ℝ) / 2 ^ 64 - ∑ k ∈ range SG1.len, SG1.cR k * ((if ((((j : ℕ) : ℤ) - ((k * 16 : ℕ) : ℤ)).natAbs) ≤ 128 then gtc SG1.aR (1 / (2 * 32)) 1 (((((j : ℕ) : ℤ) - ((k * 16 : ℕ) : ℤ) : ℤ) : ℝ) / 32) else 0) + (if j + k * 16 ≤ 128 then gtc SG1.aR (1 / (2 * 32)) 1 (((j + k * 16 : ℕ) : ℝ) / 32) else 0))| ≤ ((8589411 : ℝ) / 25000000000000000000) := by
  have hpbd := sp_C_1_pbd_1; simp only [Bool.and_eq_true] at hpbd
  have hjt : 2048 + (j - 2048) = j := by omega
  have hc := spatial_conv_nomir_sound (G := SG1) (Q := 32) (stride := 16) (kStart := 120) (nSub := 41) (D := 128) (j0 := 2048) (lenOut := 768) (B := 64) (tol := 36893488147419103232) (cs := 256) (chunks := 3) (p := 1) (by omega) (by omega) (by norm_num) (by dsimp [SG1]; omega) (by norm_num) (by norm_num) (by omega) (by norm_num) (fun k _ => by have := cb_lane (by omega) (by norm_num) g1_cp_bd (120 + k); rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun k _ => by have := cb_lane (by omega) (by norm_num) g1_cm_bd (120 + k); rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.1 d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.2 d) (Nat.pow_le_pow_right (by omega) (by omega))) SG1_l1 (by positivity) sp_C_1_phi_1 (fun k hk => by omega) (fun k hk hkl => by dsimp [SG1] at hkl; omega) sp_C_1_conv_1 (j - 2048) (by omega)
  rw [hjt] at hc; exact hc.trans (by push_cast; norm_num)
private lemma sp_C_1_Bp_2_sound {j : ℕ} (hj1 : 2048 ≤ j) (hj2 : j < 2816) :
    |(laneInt 80 sp_C_1_Bp_2 sp_C_1_Bm_2 (j - 2048) : ℝ) / 2 ^ 64 - ∑ k ∈ range SG1.len, SG1.cR k * ((if ((((j : ℕ) : ℤ) - ((k * 16 : ℕ) : ℤ)).natAbs) ≤ 128 then gtc SG1.aR (1 / (2 * 32)) 2 (((((j : ℕ) : ℤ) - ((k * 16 : ℕ) : ℤ) : ℤ) : ℝ) / 32) else 0) + (if j + k * 16 ≤ 128 then gtc SG1.aR (1 / (2 * 32)) 2 (((j + k * 16 : ℕ) : ℝ) / 32) else 0))| ≤ ((172327067 : ℝ) / 5000000000000000000000) := by
  have hpbd := sp_C_1_pbd_2; simp only [Bool.and_eq_true] at hpbd
  have hjt : 2048 + (j - 2048) = j := by omega
  have hc := spatial_conv_nomir_sound (G := SG1) (Q := 32) (stride := 16) (kStart := 120) (nSub := 41) (D := 128) (j0 := 2048) (lenOut := 768) (B := 64) (tol := 36893488147419103232) (cs := 256) (chunks := 3) (p := 2) (by omega) (by omega) (by norm_num) (by dsimp [SG1]; omega) (by norm_num) (by norm_num) (by omega) (by norm_num) (fun k _ => by have := cb_lane (by omega) (by norm_num) g1_cp_bd (120 + k); rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun k _ => by have := cb_lane (by omega) (by norm_num) g1_cm_bd (120 + k); rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.1 d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.2 d) (Nat.pow_le_pow_right (by omega) (by omega))) SG1_l1 (by positivity) sp_C_1_phi_2 (fun k hk => by omega) (fun k hk hkl => by dsimp [SG1] at hkl; omega) sp_C_1_conv_2 (j - 2048) (by omega)
  rw [hjt] at hc; exact hc.trans (by push_cast; norm_num)
private lemma sp_C_1_Bp_3_sound {j : ℕ} (hj1 : 2048 ≤ j) (hj2 : j < 2816) :
    |(laneInt 80 sp_C_1_Bp_3 sp_C_1_Bm_3 (j - 2048) : ℝ) / 2 ^ 64 - ∑ k ∈ range SG1.len, SG1.cR k * ((if ((((j : ℕ) : ℤ) - ((k * 16 : ℕ) : ℤ)).natAbs) ≤ 128 then gtc SG1.aR (1 / (2 * 32)) 3 (((((j : ℕ) : ℤ) - ((k * 16 : ℕ) : ℤ) : ℤ) : ℝ) / 32) else 0) + (if j + k * 16 ≤ 128 then gtc SG1.aR (1 / (2 * 32)) 3 (((j + k * 16 : ℕ) : ℝ) / 32) else 0))| ≤ ((117300049 : ℝ) / 50000000000000000000000) := by
  have hpbd := sp_C_1_pbd_3; simp only [Bool.and_eq_true] at hpbd
  have hjt : 2048 + (j - 2048) = j := by omega
  have hc := spatial_conv_nomir_sound (G := SG1) (Q := 32) (stride := 16) (kStart := 120) (nSub := 41) (D := 128) (j0 := 2048) (lenOut := 768) (B := 64) (tol := 36893488147419103232) (cs := 256) (chunks := 3) (p := 3) (by omega) (by omega) (by norm_num) (by dsimp [SG1]; omega) (by norm_num) (by norm_num) (by omega) (by norm_num) (fun k _ => by have := cb_lane (by omega) (by norm_num) g1_cp_bd (120 + k); rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun k _ => by have := cb_lane (by omega) (by norm_num) g1_cm_bd (120 + k); rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.1 d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.2 d) (Nat.pow_le_pow_right (by omega) (by omega))) SG1_l1 (by positivity) sp_C_1_phi_3 (fun k hk => by omega) (fun k hk hkl => by dsimp [SG1] at hkl; omega) sp_C_1_conv_3 (j - 2048) (by omega)
  rw [hjt] at hc; exact hc.trans (by push_cast; norm_num)
private lemma sp_C_1_Bp_4_sound {j : ℕ} (hj1 : 2048 ≤ j) (hj2 : j < 2816) :
    |(laneInt 80 sp_C_1_Bp_4 sp_C_1_Bm_4 (j - 2048) : ℝ) / 2 ^ 64 - ∑ k ∈ range SG1.len, SG1.cR k * ((if ((((j : ℕ) : ℤ) - ((k * 16 : ℕ) : ℤ)).natAbs) ≤ 128 then gtc SG1.aR (1 / (2 * 32)) 4 (((((j : ℕ) : ℤ) - ((k * 16 : ℕ) : ℤ) : ℤ) : ℝ) / 32) else 0) + (if j + k * 16 ≤ 128 then gtc SG1.aR (1 / (2 * 32)) 4 (((j + k * 16 : ℕ) : ℝ) / 32) else 0))| ≤ ((30757911 : ℝ) / 250000000000000000000000) := by
  have hpbd := sp_C_1_pbd_4; simp only [Bool.and_eq_true] at hpbd
  have hjt : 2048 + (j - 2048) = j := by omega
  have hc := spatial_conv_nomir_sound (G := SG1) (Q := 32) (stride := 16) (kStart := 120) (nSub := 41) (D := 128) (j0 := 2048) (lenOut := 768) (B := 64) (tol := 36893488147419103232) (cs := 256) (chunks := 3) (p := 4) (by omega) (by omega) (by norm_num) (by dsimp [SG1]; omega) (by norm_num) (by norm_num) (by omega) (by norm_num) (fun k _ => by have := cb_lane (by omega) (by norm_num) g1_cp_bd (120 + k); rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun k _ => by have := cb_lane (by omega) (by norm_num) g1_cm_bd (120 + k); rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.1 d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.2 d) (Nat.pow_le_pow_right (by omega) (by omega))) SG1_l1 (by positivity) sp_C_1_phi_4 (fun k hk => by omega) (fun k hk hkl => by dsimp [SG1] at hkl; omega) sp_C_1_conv_4 (j - 2048) (by omega)
  rw [hjt] at hc; exact hc.trans (by push_cast; norm_num)
private lemma sp_C_1_Bp_5_sound {j : ℕ} (hj1 : 2048 ≤ j) (hj2 : j < 2816) :
    |(laneInt 80 sp_C_1_Bp_5 sp_C_1_Bm_5 (j - 2048) : ℝ) / 2 ^ 64 - ∑ k ∈ range SG1.len, SG1.cR k * ((if ((((j : ℕ) : ℤ) - ((k * 16 : ℕ) : ℤ)).natAbs) ≤ 128 then gtc SG1.aR (1 / (2 * 32)) 5 (((((j : ℕ) : ℤ) - ((k * 16 : ℕ) : ℤ) : ℤ) : ℝ) / 32) else 0) + (if j + k * 16 ≤ 128 then gtc SG1.aR (1 / (2 * 32)) 5 (((j + k * 16 : ℕ) : ℝ) / 32) else 0))| ≤ ((81552689 : ℝ) / 12500000000000000000000000) := by
  have hpbd := sp_C_1_pbd_5; simp only [Bool.and_eq_true] at hpbd
  have hjt : 2048 + (j - 2048) = j := by omega
  have hc := spatial_conv_nomir_sound (G := SG1) (Q := 32) (stride := 16) (kStart := 120) (nSub := 41) (D := 128) (j0 := 2048) (lenOut := 768) (B := 64) (tol := 36893488147419103232) (cs := 256) (chunks := 3) (p := 5) (by omega) (by omega) (by norm_num) (by dsimp [SG1]; omega) (by norm_num) (by norm_num) (by omega) (by norm_num) (fun k _ => by have := cb_lane (by omega) (by norm_num) g1_cp_bd (120 + k); rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun k _ => by have := cb_lane (by omega) (by norm_num) g1_cm_bd (120 + k); rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.1 d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.2 d) (Nat.pow_le_pow_right (by omega) (by omega))) SG1_l1 (by positivity) sp_C_1_phi_5 (fun k hk => by omega) (fun k hk hkl => by dsimp [SG1] at hkl; omega) sp_C_1_conv_5 (j - 2048) (by omega)
  rw [hjt] at hc; exact hc.trans (by push_cast; norm_num)
private lemma sp_C_1_Bp_6_sound {j : ℕ} (hj1 : 2048 ≤ j) (hj2 : j < 2816) :
    |(laneInt 80 sp_C_1_Bp_6 sp_C_1_Bm_6 (j - 2048) : ℝ) / 2 ^ 64 - ∑ k ∈ range SG1.len, SG1.cR k * ((if ((((j : ℕ) : ℤ) - ((k * 16 : ℕ) : ℤ)).natAbs) ≤ 128 then gtc SG1.aR (1 / (2 * 32)) 6 (((((j : ℕ) : ℤ) - ((k * 16 : ℕ) : ℤ) : ℤ) : ℝ) / 32) else 0) + (if j + k * 16 ≤ 128 then gtc SG1.aR (1 / (2 * 32)) 6 (((j + k * 16 : ℕ) : ℝ) / 32) else 0))| ≤ ((2715921 : ℝ) / 2000000000000000000000000) := by
  have hpbd := sp_C_1_pbd_6; simp only [Bool.and_eq_true] at hpbd
  have hjt : 2048 + (j - 2048) = j := by omega
  have hc := spatial_conv_nomir_sound (G := SG1) (Q := 32) (stride := 16) (kStart := 120) (nSub := 41) (D := 128) (j0 := 2048) (lenOut := 768) (B := 64) (tol := 36893488147419103232) (cs := 256) (chunks := 3) (p := 6) (by omega) (by omega) (by norm_num) (by dsimp [SG1]; omega) (by norm_num) (by norm_num) (by omega) (by norm_num) (fun k _ => by have := cb_lane (by omega) (by norm_num) g1_cp_bd (120 + k); rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun k _ => by have := cb_lane (by omega) (by norm_num) g1_cm_bd (120 + k); rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.1 d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.2 d) (Nat.pow_le_pow_right (by omega) (by omega))) SG1_l1 (by positivity) sp_C_1_phi_6 (fun k hk => by omega) (fun k hk hkl => by dsimp [SG1] at hkl; omega) sp_C_1_conv_6 (j - 2048) (by omega)
  rw [hjt] at hc; exact hc.trans (by push_cast; norm_num)
private lemma sp_C_1_Bp_7_sound {j : ℕ} (hj1 : 2048 ≤ j) (hj2 : j < 2816) :
    |(laneInt 80 sp_C_1_Bp_7 sp_C_1_Bm_7 (j - 2048) : ℝ) / 2 ^ 64 - ∑ k ∈ range SG1.len, SG1.cR k * ((if ((((j : ℕ) : ℤ) - ((k * 16 : ℕ) : ℤ)).natAbs) ≤ 128 then gtc SG1.aR (1 / (2 * 32)) 7 (((((j : ℕ) : ℤ) - ((k * 16 : ℕ) : ℤ) : ℤ) : ℝ) / 32) else 0) + (if j + k * 16 ≤ 128 then gtc SG1.aR (1 / (2 * 32)) 7 (((j + k * 16 : ℕ) : ℝ) / 32) else 0))| ≤ ((1939337 : ℝ) / 1562500000000000000000000) := by
  have hpbd := sp_C_1_pbd_7; simp only [Bool.and_eq_true] at hpbd
  have hjt : 2048 + (j - 2048) = j := by omega
  have hc := spatial_conv_nomir_sound (G := SG1) (Q := 32) (stride := 16) (kStart := 120) (nSub := 41) (D := 128) (j0 := 2048) (lenOut := 768) (B := 64) (tol := 36893488147419103232) (cs := 256) (chunks := 3) (p := 7) (by omega) (by omega) (by norm_num) (by dsimp [SG1]; omega) (by norm_num) (by norm_num) (by omega) (by norm_num) (fun k _ => by have := cb_lane (by omega) (by norm_num) g1_cp_bd (120 + k); rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun k _ => by have := cb_lane (by omega) (by norm_num) g1_cm_bd (120 + k); rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.1 d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.2 d) (Nat.pow_le_pow_right (by omega) (by omega))) SG1_l1 (by positivity) sp_C_1_phi_7 (fun k hk => by omega) (fun k hk hkl => by dsimp [SG1] at hkl; omega) sp_C_1_conv_7 (j - 2048) (by omega)
  rw [hjt] at hc; exact hc.trans (by push_cast; norm_num)
private lemma sp_C_1_Bp_8_sound {j : ℕ} (hj1 : 2048 ≤ j) (hj2 : j < 2816) :
    |(laneInt 80 sp_C_1_Bp_8 sp_C_1_Bm_8 (j - 2048) : ℝ) / 2 ^ 64 - ∑ k ∈ range SG1.len, SG1.cR k * ((if ((((j : ℕ) : ℤ) - ((k * 16 : ℕ) : ℤ)).natAbs) ≤ 128 then gtc SG1.aR (1 / (2 * 32)) 8 (((((j : ℕ) : ℤ) - ((k * 16 : ℕ) : ℤ) : ℤ) : ℝ) / 32) else 0) + (if j + k * 16 ≤ 128 then gtc SG1.aR (1 / (2 * 32)) 8 (((j + k * 16 : ℕ) : ℝ) / 32) else 0))| ≤ ((2740549 : ℝ) / 2500000000000000000000000) := by
  have hpbd := sp_C_1_pbd_8; simp only [Bool.and_eq_true] at hpbd
  have hjt : 2048 + (j - 2048) = j := by omega
  have hc := spatial_conv_nomir_sound (G := SG1) (Q := 32) (stride := 16) (kStart := 120) (nSub := 41) (D := 128) (j0 := 2048) (lenOut := 768) (B := 64) (tol := 36893488147419103232) (cs := 256) (chunks := 3) (p := 8) (by omega) (by omega) (by norm_num) (by dsimp [SG1]; omega) (by norm_num) (by norm_num) (by omega) (by norm_num) (fun k _ => by have := cb_lane (by omega) (by norm_num) g1_cp_bd (120 + k); rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun k _ => by have := cb_lane (by omega) (by norm_num) g1_cm_bd (120 + k); rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.1 d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.2 d) (Nat.pow_le_pow_right (by omega) (by omega))) SG1_l1 (by positivity) sp_C_1_phi_8 (fun k hk => by omega) (fun k hk hkl => by dsimp [SG1] at hkl; omega) sp_C_1_conv_8 (j - 2048) (by omega)
  rw [hjt] at hc; exact hc.trans (by push_cast; norm_num)
theorem sp_C_1_sound {j : ℕ} (hj1 : 2048 ≤ j) (hj2 : j < 2816) {u : ℝ} (hu : |u| ≤ 1) :
    |SG1.spatial ((j : ℝ) / 32 + u / (2 * 32)) -
      ∑ p ∈ range (8 + 1), (laneInt 80 (sp_C_1_BpFn p) (sp_C_1_BmFn p) (j - 2048) : ℝ) / 2 ^ 64 * u ^ p| ≤ ((982287671 : ℝ) / 1000000000000000000) := by
  have hBp_all : ∀ p ≤ 8, |(laneInt 80 (sp_C_1_BpFn p) (sp_C_1_BmFn p) (j - 2048) : ℝ) / 2 ^ 64 - ∑ k ∈ range SG1.len, SG1.cR k * ((if ((((j : ℕ) : ℤ) - ((k * 16 : ℕ) : ℤ)).natAbs) ≤ 128 then gtc SG1.aR (1 / (2 * 32)) p (((((j : ℕ) : ℤ) - ((k * 16 : ℕ) : ℤ) : ℤ) : ℝ) / 32) else 0) + (if j + k * 16 ≤ 128 then gtc SG1.aR (1 / (2 * 32)) p (((j + k * 16 : ℕ) : ℝ) / 32) else 0))| ≤ (fun p => match p with | 0 => (((171776631 : ℝ) / 100000000000000000000)) | 1 => (((8589411 : ℝ) / 25000000000000000000)) | 2 => (((172327067 : ℝ) / 5000000000000000000000)) | 3 => (((117300049 : ℝ) / 50000000000000000000000)) | 4 => (((30757911 : ℝ) / 250000000000000000000000)) | 5 => (((81552689 : ℝ) / 12500000000000000000000000)) | 6 => (((2715921 : ℝ) / 2000000000000000000000000)) | 7 => (((1939337 : ℝ) / 1562500000000000000000000)) | 8 => (((2740549 : ℝ) / 2500000000000000000000000)) | _ => 0) p := by
    intro p hp; match p with
    | 0 => exact sp_C_1_Bp_0_sound hj1 hj2
    | 1 => exact sp_C_1_Bp_1_sound hj1 hj2
    | 2 => exact sp_C_1_Bp_2_sound hj1 hj2
    | 3 => exact sp_C_1_Bp_3_sound hj1 hj2
    | 4 => exact sp_C_1_Bp_4_sound hj1 hj2
    | 5 => exact sp_C_1_Bp_5_sound hj1 hj2
    | 6 => exact sp_C_1_Bp_6_sound hj1 hj2
    | 7 => exact sp_C_1_Bp_7_sound hj1 hj2
    | 8 => exact sp_C_1_Bp_8_sound hj1 hj2
    | _ + 9 => omega
  have hpi := pi_bounds
  have hgt := group_spatial_taylor (G := SG1) (Q := 32) (stride := 16) (D := 128) (m := 8) (η := 1 / (2 * 32)) (A := ((98569 : ℝ) / 500000)) (B := ((76707 : ℝ) / 200000000)) rfl (by omega) (by omega) (by norm_num [SG1]) (by positivity) (by norm_num) (by simp only [SG1, SGroup.aR]; push_cast; linarith only [hpi.2]) (by simp only [SG1, SGroup.aR]; push_cast; linarith only [hpi.2]) SG1_l1 hBp_all hu
  have hec : ecoef ((98569 : ℝ) / 500000) ((76707 : ℝ) / 200000000) (8 + 1) ≤ ((23145373 : ℝ) / 10000000000000000000) := by
    simpa using ecoef_le_of_rat ((98569 : ℚ) / 500000) ((76707 : ℚ) / 200000000) ((23145373 : ℚ) / 10000000000000000000) (8 + 1) (by decide +kernel)
  have ht := exp_pi_le (by omega : 0 < 8192) (by positivity : 0 < 5000000000000000) c_sp_C_1_tail
  have ht' : Real.exp (-π * SG1.aR * ((128 + 1 : ℝ) / 32 - 1 / (2 * 32)) ^ 2) ≤ ((74923 : ℝ) / 5000000000000000) := by
    push_cast at ht
    rw [show -π * SG1.aR * ((128 + 1 : ℝ) / 32 - 1 / (2 * 32)) ^ 2 = π * ((((-66049) : ℝ) / 8192)) by simp [SG1, SGroup.aR]; ring]
    exact ht
  rw [show u / (2 * (32 : ℝ)) = 1 / (2 * 32) * u by ring]
  refine hgt.trans ?_
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  push_cast; linarith only [hec, ht']

end SignUnc.Swar
