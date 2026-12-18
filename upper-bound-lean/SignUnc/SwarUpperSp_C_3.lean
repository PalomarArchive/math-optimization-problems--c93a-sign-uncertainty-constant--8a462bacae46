module

public import SignUnc.SwarUpperBase
public import SUCert.SwarSp_C_3
import SignUnc.SwarUpperSp_C_5

@[expose] public section

namespace SignUnc.Swar

open Finset BigOperators Real SignUnc SignUnc.Chk Ival.Ball

private lemma gtc_eq_base (a QR : ℝ) (p d : ℕ) :
    Real.exp (-π * a * ((d : ℝ) / QR) ^ 2) *
      ecoef (((0 + (d : ℤ) : ℤ) : ℝ) * (-2 * π * a * (1 / (2 * QR)) / QR)) (-π * a * (1 / (2 * QR)) ^ 2) p =
    gtc a (1 / (2 * QR)) p ((d : ℝ) / QR) := by
  unfold gtc; refine congrArg _ (congrArg (fun x => ecoef x _ _) ?_); push_cast; ring

noncomputable def sp_C_3_BpFn : ℕ → ℕ | 0 => sp_C_3_Bp_0 | 1 => sp_C_3_Bp_1 | 2 => sp_C_3_Bp_2 | 3 => sp_C_3_Bp_3 | 4 => sp_C_3_Bp_4 | 5 => sp_C_3_Bp_5 | 6 => sp_C_3_Bp_6 | 7 => sp_C_3_Bp_7 | 8 => sp_C_3_Bp_8 | 9 => sp_C_3_Bp_9 | 10 => sp_C_3_Bp_10 | 11 => sp_C_3_Bp_11 | _ => 0
noncomputable def sp_C_3_BmFn : ℕ → ℕ | 0 => sp_C_3_Bm_0 | 1 => sp_C_3_Bm_1 | 2 => sp_C_3_Bm_2 | 3 => sp_C_3_Bm_3 | 4 => sp_C_3_Bm_4 | 5 => sp_C_3_Bm_5 | 6 => sp_C_3_Bm_6 | 7 => sp_C_3_Bm_7 | 8 => sp_C_3_Bm_8 | 9 => sp_C_3_Bm_9 | 10 => sp_C_3_Bm_10 | 11 => sp_C_3_Bm_11 | _ => 0
lemma sp_C_3_B_bd (p t : ℕ) : lane 80 (sp_C_3_BpFn p) t < 2 ^ 74 ∧ lane 80 (sp_C_3_BmFn p) t < 2 ^ 74 := by
  match p with
  | 0 => have h := sp_C_3_pbd_0; simp only [Bool.and_eq_true] at h; exact ⟨lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.1.2 t) (Nat.pow_le_pow_right (by omega) (by omega)), lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.2 t) (Nat.pow_le_pow_right (by omega) (by omega))⟩
  | 1 => have h := sp_C_3_pbd_1; simp only [Bool.and_eq_true] at h; exact ⟨lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.1.2 t) (Nat.pow_le_pow_right (by omega) (by omega)), lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.2 t) (Nat.pow_le_pow_right (by omega) (by omega))⟩
  | 2 => have h := sp_C_3_pbd_2; simp only [Bool.and_eq_true] at h; exact ⟨lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.1.2 t) (Nat.pow_le_pow_right (by omega) (by omega)), lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.2 t) (Nat.pow_le_pow_right (by omega) (by omega))⟩
  | 3 => have h := sp_C_3_pbd_3; simp only [Bool.and_eq_true] at h; exact ⟨lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.1.2 t) (Nat.pow_le_pow_right (by omega) (by omega)), lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.2 t) (Nat.pow_le_pow_right (by omega) (by omega))⟩
  | 4 => have h := sp_C_3_pbd_4; simp only [Bool.and_eq_true] at h; exact ⟨lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.1.2 t) (Nat.pow_le_pow_right (by omega) (by omega)), lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.2 t) (Nat.pow_le_pow_right (by omega) (by omega))⟩
  | 5 => have h := sp_C_3_pbd_5; simp only [Bool.and_eq_true] at h; exact ⟨lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.1.2 t) (Nat.pow_le_pow_right (by omega) (by omega)), lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.2 t) (Nat.pow_le_pow_right (by omega) (by omega))⟩
  | 6 => have h := sp_C_3_pbd_6; simp only [Bool.and_eq_true] at h; exact ⟨lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.1.2 t) (Nat.pow_le_pow_right (by omega) (by omega)), lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.2 t) (Nat.pow_le_pow_right (by omega) (by omega))⟩
  | 7 => have h := sp_C_3_pbd_7; simp only [Bool.and_eq_true] at h; exact ⟨lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.1.2 t) (Nat.pow_le_pow_right (by omega) (by omega)), lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.2 t) (Nat.pow_le_pow_right (by omega) (by omega))⟩
  | 8 => have h := sp_C_3_pbd_8; simp only [Bool.and_eq_true] at h; exact ⟨lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.1.2 t) (Nat.pow_le_pow_right (by omega) (by omega)), lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.2 t) (Nat.pow_le_pow_right (by omega) (by omega))⟩
  | 9 => have h := sp_C_3_pbd_9; simp only [Bool.and_eq_true] at h; exact ⟨lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.1.2 t) (Nat.pow_le_pow_right (by omega) (by omega)), lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.2 t) (Nat.pow_le_pow_right (by omega) (by omega))⟩
  | 10 => have h := sp_C_3_pbd_10; simp only [Bool.and_eq_true] at h; exact ⟨lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.1.2 t) (Nat.pow_le_pow_right (by omega) (by omega)), lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.2 t) (Nat.pow_le_pow_right (by omega) (by omega))⟩
  | 11 => have h := sp_C_3_pbd_11; simp only [Bool.and_eq_true] at h; exact ⟨lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.1.2 t) (Nat.pow_le_pow_right (by omega) (by omega)), lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.2 t) (Nat.pow_le_pow_right (by omega) (by omega))⟩
  | _ + 12 => simp [sp_C_3_BpFn, sp_C_3_BmFn, lane_zero]
private lemma sp_C_3_phi0_sound : ∀ d ≤ 67, |(lane 80 sp_C_3_phip_0 d : ℝ) / 2 ^ 64 - Real.exp (-π * SG3.aR * ((d : ℝ) / 32) ^ 2)| ≤ ((166721021 : ℝ) / 10000000000000000000000) := by
  have hrec := sp_C_3_rec; simp only [Bool.and_eq_true, beq_iff_eq] at hrec
  have hd0 := exp_pi_near (by omega : 0 < 512) c_sp_C_3_d0
  have hw := exp_pi_near (by omega : 0 < 256) c_sp_C_3_w
  have hdw := checkScaleConstW_of_forall 80 80 18221751824408159412 0 64 36893488147419103232 67 _ 0 _ 0 (fun j hj => by simpa using checkScaleConstChk_sound 256 80 80 18221751824408159412 0 64 36893488147419103232 1 0 67 _ 0 _ 0 hrec.1.2 j (by omega) (by omega))
  have hew := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 67 _ 0 _ 0 _ 0 (fun j hj => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 1 0 67 _ 0 _ 0 _ 0 hrec.2 j (by omega) (by omega))
  have her := exp_rec_cert_sound (W := 80) (P := 64) (N := 67) (tol := 36893488147419103232) (c := SG3.aR) (y0 := 0) (Δ := 1 / 32) (e0 := 16 / 2 ^ 64) (ew := 16 / 2 ^ 64) (by norm_num [SG3, SGroup.aR]) (by norm_num) (by norm_num) (by positivity) (by positivity) (by rw [hrec.1.1.1]; norm_num) (by rw [hrec.1.1.2]; convert hd0 using 3; simp [SG3, SGroup.aR]; ring) (by convert hw using 3; simp [SG3, SGroup.aR]; ring) hdw hew (by norm_num) (by norm_num)
  intro d hd; have h := her d hd; rw [zero_add, show (d : ℝ) * (1 / 32) = (d : ℝ) / 32 by ring] at h
  exact h.trans (by (have hdR : (d : ℝ) ≤ 67 := by exact_mod_cast hd); push_cast; linarith only [hdR])
private lemma sp_C_3_al : |(((0 : ℤ) - 113187804032455044 : ℤ) : ℝ) / 2 ^ 64 - (-2 * π * SG3.aR * (1 / (2 * 32)) / 32)| ≤ 16 / 2 ^ 64 := by
  have h := pi_mul_near (by omega : 0 < 512) c_sp_C_3_al; convert h using 2; simp [SG3, SGroup.aR]; ring
private lemma sp_C_3_tb : |(((0 : ℤ) - 56593902016227522 : ℤ) : ℝ) / 2 ^ 64 - 2 * (-π * SG3.aR * (1 / (2 * 32)) ^ 2)| ≤ 16 / 2 ^ 64 := by
  have h := pi_mul_near (by omega : 0 < 1024) c_sp_C_3_tb; convert h using 2; simp [SG3, SGroup.aR]; ring
private lemma sp_C_3_phi_0 : ∀ d ≤ 67, |(laneInt 80 sp_C_3_phip_0 sp_C_3_phim_0 d : ℝ) / 2 ^ 64 - gtc SG3.aR (1 / (2 * 32)) 0 ((d : ℝ) / 32)| ≤ ((166721021 : ℝ) / 10000000000000000000000) := fun d hd => by
  simpa [gtc, sp_C_3_phim_0, laneInt, lane_zero] using sp_C_3_phi0_sound d hd
private lemma sp_C_3_phi_1 : ∀ d ≤ 67, |(laneInt 80 sp_C_3_phip_1 sp_C_3_phim_1 d : ℝ) / 2 ^ 64 - gtc SG3.aR (1 / (2 * 32)) 1 ((d : ℝ) / 32)| ≤ ((697035029 : ℝ) / 100000000000000000000000) := fun d hd => by
  have hpbd0 := sp_C_3_pbd_0; simp only [Bool.and_eq_true] at hpbd0
  have hes1 := checkEserStream_of_forall 80 64 1 36893488147419103232 0 113187804032455044 0 0 68 0 0 0 sp_C_3_phip_0 0 sp_C_3_phip_1 sp_C_3_phim_1 (fun k hk => by simpa using checkEserChk_sound 256 80 64 1 36893488147419103232 0 113187804032455044 0 0 1 0 68 0 0 0 _ _ _ _ sp_C_3_eser_1 k (by omega) (by omega))
  have hm := mul_idx_scale_sound (by omega : 0 < 1) hes1 sp_C_3_al (u := fun k => gtc SG3.aR (1 / (2 * 32)) 0 ((k : ℝ) / 32)) (δu := ((166721021 : ℝ) / 10000000000000000000000)) (Mu := (2 : ℝ) ^ 65 / 2 ^ 64 + ((166721021 : ℝ) / 10000000000000000000000)) (fun k hk => by simpa [sp_C_3_phim_0] using sp_C_3_phi_0 k (by omega)) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hpbd0.1.1.1 hpbd0.1.1.2 (sp_C_3_phi_0 k (by omega))) (by positivity) (by positivity) d (by omega)
  rw [show gtc SG3.aR (1 / (2 * 32)) 1 ((d : ℝ) / 32) = ((0 + (d : ℤ) : ℤ) : ℝ) * (-2 * π * SG3.aR * (1 / (2 * 32)) / 32) * gtc SG3.aR (1 / (2 * 32)) 0 ((d : ℝ) / 32) / (1 : ℕ) by simp [gtc]; ring]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)]
  have hdR : (d : ℝ) ≤ 67 := by exact_mod_cast hd
  norm_num; linarith only [hdR]
private lemma sp_C_3_phi_2 : ∀ d ≤ 67, |(laneInt 80 sp_C_3_phip_2 sp_C_3_phim_2 d : ℝ) / 2 ^ 64 - gtc SG3.aR (1 / (2 * 32)) 2 ((d : ℝ) / 32)| ≤ ((9131823 : ℝ) / 6250000000000000000000) := fun d hd => by
  have hp0 := sp_C_3_pbd_0; have hp1 := sp_C_3_pbd_1; simp only [Bool.and_eq_true] at hp0 hp1
  have hes := checkEserStream_of_forall 80 64 2 36893488147419103232 0 113187804032455044 0 56593902016227522 68 0 sp_C_3_phip_0 sp_C_3_phim_0 sp_C_3_phip_1 sp_C_3_phim_1 sp_C_3_phip_2 sp_C_3_phim_2 (fun k hk => by simpa using checkEserChk_sound 256 80 64 2 36893488147419103232 0 113187804032455044 0 56593902016227522 1 0 68 0 _ _ _ _ _ _ sp_C_3_eser_2 k (by omega) (by omega))
  have hm := eser_step_sound (p := 0) hes sp_C_3_al sp_C_3_tb (base := fun k => Real.exp (-π * SG3.aR * ((k : ℝ) / 32) ^ 2)) (δ0 := ((166721021 : ℝ) / 10000000000000000000000)) (δ1 := ((697035029 : ℝ) / 100000000000000000000000)) (M0 := (2 : ℝ) ^ 65 / 2 ^ 64 + ((166721021 : ℝ) / 10000000000000000000000)) (M1 := (2 : ℝ) ^ 60 / 2 ^ 64 + ((697035029 : ℝ) / 100000000000000000000000)) (fun k hk => by rw [gtc_eq_base]; exact sp_C_3_phi_0 k (by omega)) (fun k hk => by rw [gtc_eq_base]; exact sp_C_3_phi_1 k (by omega)) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp0.1.1.1 hp0.1.1.2 (by rw [gtc_eq_base]; exact sp_C_3_phi_0 k (by omega))) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp1.1.1.1 hp1.1.1.2 (by rw [gtc_eq_base]; exact sp_C_3_phi_1 k (by omega))) (by positivity) (by positivity) (by positivity) (by positivity) d (by omega)
  rw [← gtc_eq_base SG3.aR 32 2 d]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)]
  have hdR : (d : ℝ) ≤ 67 := by exact_mod_cast hd
  norm_num; linarith only [hdR]
private lemma sp_C_3_phi_3 : ∀ d ≤ 67, |(laneInt 80 sp_C_3_phip_3 sp_C_3_phim_3 d : ℝ) / 2 ^ 64 - gtc SG3.aR (1 / (2 * 32)) 3 ((d : ℝ) / 32)| ≤ ((20745997 : ℝ) / 100000000000000000000000) := fun d hd => by
  have hp0 := sp_C_3_pbd_1; have hp1 := sp_C_3_pbd_2; simp only [Bool.and_eq_true] at hp0 hp1
  have hes := checkEserStream_of_forall 80 64 3 55340232221128654848 0 113187804032455044 0 56593902016227522 68 0 sp_C_3_phip_1 sp_C_3_phim_1 sp_C_3_phip_2 sp_C_3_phim_2 sp_C_3_phip_3 sp_C_3_phim_3 (fun k hk => by simpa using checkEserChk_sound 256 80 64 3 55340232221128654848 0 113187804032455044 0 56593902016227522 1 0 68 0 _ _ _ _ _ _ sp_C_3_eser_3 k (by omega) (by omega))
  have hm := eser_step_sound (p := 1) hes sp_C_3_al sp_C_3_tb (base := fun k => Real.exp (-π * SG3.aR * ((k : ℝ) / 32) ^ 2)) (δ0 := ((697035029 : ℝ) / 100000000000000000000000)) (δ1 := ((9131823 : ℝ) / 6250000000000000000000)) (M0 := (2 : ℝ) ^ 60 / 2 ^ 64 + ((697035029 : ℝ) / 100000000000000000000000)) (M1 := (2 : ℝ) ^ 55 / 2 ^ 64 + ((9131823 : ℝ) / 6250000000000000000000)) (fun k hk => by rw [gtc_eq_base]; exact sp_C_3_phi_1 k (by omega)) (fun k hk => by rw [gtc_eq_base]; exact sp_C_3_phi_2 k (by omega)) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp0.1.1.1 hp0.1.1.2 (by rw [gtc_eq_base]; exact sp_C_3_phi_1 k (by omega))) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp1.1.1.1 hp1.1.1.2 (by rw [gtc_eq_base]; exact sp_C_3_phi_2 k (by omega))) (by positivity) (by positivity) (by positivity) (by positivity) d (by omega)
  rw [← gtc_eq_base SG3.aR 32 3 d]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)]
  have hdR : (d : ℝ) ≤ 67 := by exact_mod_cast hd
  norm_num; linarith only [hdR]
private lemma sp_C_3_phi_4 : ∀ d ≤ 67, |(laneInt 80 sp_C_3_phip_4 sp_C_3_phim_4 d : ℝ) / 2 ^ 64 - gtc SG3.aR (1 / (2 * 32)) 4 ((d : ℝ) / 32)| ≤ ((224846649 : ℝ) / 10000000000000000000000000) := fun d hd => by
  have hp0 := sp_C_3_pbd_2; have hp1 := sp_C_3_pbd_3; simp only [Bool.and_eq_true] at hp0 hp1
  have hes := checkEserStream_of_forall 80 64 4 55340232221128654848 0 113187804032455044 0 56593902016227522 68 0 sp_C_3_phip_2 sp_C_3_phim_2 sp_C_3_phip_3 sp_C_3_phim_3 sp_C_3_phip_4 sp_C_3_phim_4 (fun k hk => by simpa using checkEserChk_sound 256 80 64 4 55340232221128654848 0 113187804032455044 0 56593902016227522 1 0 68 0 _ _ _ _ _ _ sp_C_3_eser_4 k (by omega) (by omega))
  have hm := eser_step_sound (p := 2) hes sp_C_3_al sp_C_3_tb (base := fun k => Real.exp (-π * SG3.aR * ((k : ℝ) / 32) ^ 2)) (δ0 := ((9131823 : ℝ) / 6250000000000000000000)) (δ1 := ((20745997 : ℝ) / 100000000000000000000000)) (M0 := (2 : ℝ) ^ 55 / 2 ^ 64 + ((9131823 : ℝ) / 6250000000000000000000)) (M1 := (2 : ℝ) ^ 50 / 2 ^ 64 + ((20745997 : ℝ) / 100000000000000000000000)) (fun k hk => by rw [gtc_eq_base]; exact sp_C_3_phi_2 k (by omega)) (fun k hk => by rw [gtc_eq_base]; exact sp_C_3_phi_3 k (by omega)) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp0.1.1.1 hp0.1.1.2 (by rw [gtc_eq_base]; exact sp_C_3_phi_2 k (by omega))) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp1.1.1.1 hp1.1.1.2 (by rw [gtc_eq_base]; exact sp_C_3_phi_3 k (by omega))) (by positivity) (by positivity) (by positivity) (by positivity) d (by omega)
  rw [← gtc_eq_base SG3.aR 32 4 d]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)]
  have hdR : (d : ℝ) ≤ 67 := by exact_mod_cast hd
  norm_num; linarith only [hdR]
private lemma sp_C_3_phi_5 : ∀ d ≤ 67, |(laneInt 80 sp_C_3_phip_5 sp_C_3_phim_5 d : ℝ) / 2 ^ 64 - gtc SG3.aR (1 / (2 * 32)) 5 ((d : ℝ) / 32)| ≤ ((40388333 : ℝ) / 20000000000000000000000000) := fun d hd => by
  have hp0 := sp_C_3_pbd_3; have hp1 := sp_C_3_pbd_4; simp only [Bool.and_eq_true] at hp0 hp1
  have hes := checkEserStream_of_forall 80 64 5 73786976294838206464 0 113187804032455044 0 56593902016227522 68 0 sp_C_3_phip_3 sp_C_3_phim_3 sp_C_3_phip_4 sp_C_3_phim_4 sp_C_3_phip_5 sp_C_3_phim_5 (fun k hk => by simpa using checkEserChk_sound 256 80 64 5 73786976294838206464 0 113187804032455044 0 56593902016227522 1 0 68 0 _ _ _ _ _ _ sp_C_3_eser_5 k (by omega) (by omega))
  have hm := eser_step_sound (p := 3) hes sp_C_3_al sp_C_3_tb (base := fun k => Real.exp (-π * SG3.aR * ((k : ℝ) / 32) ^ 2)) (δ0 := ((20745997 : ℝ) / 100000000000000000000000)) (δ1 := ((224846649 : ℝ) / 10000000000000000000000000)) (M0 := (2 : ℝ) ^ 50 / 2 ^ 64 + ((20745997 : ℝ) / 100000000000000000000000)) (M1 := (2 : ℝ) ^ 45 / 2 ^ 64 + ((224846649 : ℝ) / 10000000000000000000000000)) (fun k hk => by rw [gtc_eq_base]; exact sp_C_3_phi_3 k (by omega)) (fun k hk => by rw [gtc_eq_base]; exact sp_C_3_phi_4 k (by omega)) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp0.1.1.1 hp0.1.1.2 (by rw [gtc_eq_base]; exact sp_C_3_phi_3 k (by omega))) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp1.1.1.1 hp1.1.1.2 (by rw [gtc_eq_base]; exact sp_C_3_phi_4 k (by omega))) (by positivity) (by positivity) (by positivity) (by positivity) d (by omega)
  rw [← gtc_eq_base SG3.aR 32 5 d]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)]
  have hdR : (d : ℝ) ≤ 67 := by exact_mod_cast hd
  norm_num; linarith only [hdR]
private lemma sp_C_3_phi_6 : ∀ d ≤ 67, |(laneInt 80 sp_C_3_phip_6 sp_C_3_phim_6 d : ℝ) / 2 ^ 64 - gtc SG3.aR (1 / (2 * 32)) 6 ((d : ℝ) / 32)| ≤ ((37200731 : ℝ) / 200000000000000000000000000) := fun d hd => by
  have hp0 := sp_C_3_pbd_4; have hp1 := sp_C_3_pbd_5; simp only [Bool.and_eq_true] at hp0 hp1
  have hes := checkEserStream_of_forall 80 64 6 73786976294838206464 0 113187804032455044 0 56593902016227522 68 0 sp_C_3_phip_4 sp_C_3_phim_4 sp_C_3_phip_5 sp_C_3_phim_5 sp_C_3_phip_6 sp_C_3_phim_6 (fun k hk => by simpa using checkEserChk_sound 256 80 64 6 73786976294838206464 0 113187804032455044 0 56593902016227522 1 0 68 0 _ _ _ _ _ _ sp_C_3_eser_6 k (by omega) (by omega))
  have hm := eser_step_sound (p := 4) hes sp_C_3_al sp_C_3_tb (base := fun k => Real.exp (-π * SG3.aR * ((k : ℝ) / 32) ^ 2)) (δ0 := ((224846649 : ℝ) / 10000000000000000000000000)) (δ1 := ((40388333 : ℝ) / 20000000000000000000000000)) (M0 := (2 : ℝ) ^ 45 / 2 ^ 64 + ((224846649 : ℝ) / 10000000000000000000000000)) (M1 := (2 : ℝ) ^ 39 / 2 ^ 64 + ((40388333 : ℝ) / 20000000000000000000000000)) (fun k hk => by rw [gtc_eq_base]; exact sp_C_3_phi_4 k (by omega)) (fun k hk => by rw [gtc_eq_base]; exact sp_C_3_phi_5 k (by omega)) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp0.1.1.1 hp0.1.1.2 (by rw [gtc_eq_base]; exact sp_C_3_phi_4 k (by omega))) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp1.1.1.1 hp1.1.1.2 (by rw [gtc_eq_base]; exact sp_C_3_phi_5 k (by omega))) (by positivity) (by positivity) (by positivity) (by positivity) d (by omega)
  rw [← gtc_eq_base SG3.aR 32 6 d]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)]
  have hdR : (d : ℝ) ≤ 67 := by exact_mod_cast hd
  norm_num; linarith only [hdR]
private lemma sp_C_3_phi_7 : ∀ d ≤ 67, |(laneInt 80 sp_C_3_phip_7 sp_C_3_phim_7 d : ℝ) / 2 ^ 64 - gtc SG3.aR (1 / (2 * 32)) 7 ((d : ℝ) / 32)| ≤ ((50530499 : ℝ) / 1000000000000000000000000000) := fun d hd => by
  have hp0 := sp_C_3_pbd_5; have hp1 := sp_C_3_pbd_6; simp only [Bool.and_eq_true] at hp0 hp1
  have hes := checkEserStream_of_forall 80 64 7 92233720368547758080 0 113187804032455044 0 56593902016227522 68 0 sp_C_3_phip_5 sp_C_3_phim_5 sp_C_3_phip_6 sp_C_3_phim_6 sp_C_3_phip_7 sp_C_3_phim_7 (fun k hk => by simpa using checkEserChk_sound 256 80 64 7 92233720368547758080 0 113187804032455044 0 56593902016227522 1 0 68 0 _ _ _ _ _ _ sp_C_3_eser_7 k (by omega) (by omega))
  have hm := eser_step_sound (p := 5) hes sp_C_3_al sp_C_3_tb (base := fun k => Real.exp (-π * SG3.aR * ((k : ℝ) / 32) ^ 2)) (δ0 := ((40388333 : ℝ) / 20000000000000000000000000)) (δ1 := ((37200731 : ℝ) / 200000000000000000000000000)) (M0 := (2 : ℝ) ^ 39 / 2 ^ 64 + ((40388333 : ℝ) / 20000000000000000000000000)) (M1 := (2 : ℝ) ^ 34 / 2 ^ 64 + ((37200731 : ℝ) / 200000000000000000000000000)) (fun k hk => by rw [gtc_eq_base]; exact sp_C_3_phi_5 k (by omega)) (fun k hk => by rw [gtc_eq_base]; exact sp_C_3_phi_6 k (by omega)) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp0.1.1.1 hp0.1.1.2 (by rw [gtc_eq_base]; exact sp_C_3_phi_5 k (by omega))) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp1.1.1.1 hp1.1.1.2 (by rw [gtc_eq_base]; exact sp_C_3_phi_6 k (by omega))) (by positivity) (by positivity) (by positivity) (by positivity) d (by omega)
  rw [← gtc_eq_base SG3.aR 32 7 d]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)]
  have hdR : (d : ℝ) ≤ 67 := by exact_mod_cast hd
  norm_num; linarith only [hdR]
private lemma sp_C_3_phi_8 : ∀ d ≤ 67, |(laneInt 80 sp_C_3_phip_8 sp_C_3_phim_8 d : ℝ) / 2 ^ 64 - gtc SG3.aR (1 / (2 * 32)) 8 ((d : ℝ) / 32)| ≤ ((365493289 : ℝ) / 10000000000000000000000000000) := fun d hd => by
  have hp0 := sp_C_3_pbd_6; have hp1 := sp_C_3_pbd_7; simp only [Bool.and_eq_true] at hp0 hp1
  have hes := checkEserStream_of_forall 80 64 8 92233720368547758080 0 113187804032455044 0 56593902016227522 68 0 sp_C_3_phip_6 sp_C_3_phim_6 sp_C_3_phip_7 sp_C_3_phim_7 sp_C_3_phip_8 sp_C_3_phim_8 (fun k hk => by simpa using checkEserChk_sound 256 80 64 8 92233720368547758080 0 113187804032455044 0 56593902016227522 1 0 68 0 _ _ _ _ _ _ sp_C_3_eser_8 k (by omega) (by omega))
  have hm := eser_step_sound (p := 6) hes sp_C_3_al sp_C_3_tb (base := fun k => Real.exp (-π * SG3.aR * ((k : ℝ) / 32) ^ 2)) (δ0 := ((37200731 : ℝ) / 200000000000000000000000000)) (δ1 := ((50530499 : ℝ) / 1000000000000000000000000000)) (M0 := (2 : ℝ) ^ 34 / 2 ^ 64 + ((37200731 : ℝ) / 200000000000000000000000000)) (M1 := (2 : ℝ) ^ 28 / 2 ^ 64 + ((50530499 : ℝ) / 1000000000000000000000000000)) (fun k hk => by rw [gtc_eq_base]; exact sp_C_3_phi_6 k (by omega)) (fun k hk => by rw [gtc_eq_base]; exact sp_C_3_phi_7 k (by omega)) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp0.1.1.1 hp0.1.1.2 (by rw [gtc_eq_base]; exact sp_C_3_phi_6 k (by omega))) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp1.1.1.1 hp1.1.1.2 (by rw [gtc_eq_base]; exact sp_C_3_phi_7 k (by omega))) (by positivity) (by positivity) (by positivity) (by positivity) d (by omega)
  rw [← gtc_eq_base SG3.aR 32 8 d]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)]
  have hdR : (d : ℝ) ≤ 67 := by exact_mod_cast hd
  norm_num; linarith only [hdR]
private lemma sp_C_3_phi_9 : ∀ d ≤ 67, |(laneInt 80 sp_C_3_phip_9 sp_C_3_phim_9 d : ℝ) / 2 ^ 64 - gtc SG3.aR (1 / (2 * 32)) 9 ((d : ℝ) / 32)| ≤ ((15130727 : ℝ) / 400000000000000000000000000) := fun d hd => by
  have hp0 := sp_C_3_pbd_7; have hp1 := sp_C_3_pbd_8; simp only [Bool.and_eq_true] at hp0 hp1
  have hes := checkEserStream_of_forall 80 64 9 110680464442257309696 0 113187804032455044 0 56593902016227522 68 0 sp_C_3_phip_7 sp_C_3_phim_7 sp_C_3_phip_8 sp_C_3_phim_8 sp_C_3_phip_9 sp_C_3_phim_9 (fun k hk => by simpa using checkEserChk_sound 256 80 64 9 110680464442257309696 0 113187804032455044 0 56593902016227522 1 0 68 0 _ _ _ _ _ _ sp_C_3_eser_9 k (by omega) (by omega))
  have hm := eser_step_sound (p := 7) hes sp_C_3_al sp_C_3_tb (base := fun k => Real.exp (-π * SG3.aR * ((k : ℝ) / 32) ^ 2)) (δ0 := ((50530499 : ℝ) / 1000000000000000000000000000)) (δ1 := ((365493289 : ℝ) / 10000000000000000000000000000)) (M0 := (2 : ℝ) ^ 28 / 2 ^ 64 + ((50530499 : ℝ) / 1000000000000000000000000000)) (M1 := (2 : ℝ) ^ 23 / 2 ^ 64 + ((365493289 : ℝ) / 10000000000000000000000000000)) (fun k hk => by rw [gtc_eq_base]; exact sp_C_3_phi_7 k (by omega)) (fun k hk => by rw [gtc_eq_base]; exact sp_C_3_phi_8 k (by omega)) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp0.1.1.1 hp0.1.1.2 (by rw [gtc_eq_base]; exact sp_C_3_phi_7 k (by omega))) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp1.1.1.1 hp1.1.1.2 (by rw [gtc_eq_base]; exact sp_C_3_phi_8 k (by omega))) (by positivity) (by positivity) (by positivity) (by positivity) d (by omega)
  rw [← gtc_eq_base SG3.aR 32 9 d]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)]
  have hdR : (d : ℝ) ≤ 67 := by exact_mod_cast hd
  norm_num; linarith only [hdR]
private lemma sp_C_3_phi_10 : ∀ d ≤ 67, |(laneInt 80 sp_C_3_phip_10 sp_C_3_phim_10 d : ℝ) / 2 ^ 64 - gtc SG3.aR (1 / (2 * 32)) 10 ((d : ℝ) / 32)| ≤ ((1331733 : ℝ) / 39062500000000000000000000) := fun d hd => by
  have hp0 := sp_C_3_pbd_8; have hp1 := sp_C_3_pbd_9; simp only [Bool.and_eq_true] at hp0 hp1
  have hes := checkEserStream_of_forall 80 64 10 110680464442257309696 0 113187804032455044 0 56593902016227522 68 0 sp_C_3_phip_8 sp_C_3_phim_8 sp_C_3_phip_9 sp_C_3_phim_9 sp_C_3_phip_10 sp_C_3_phim_10 (fun k hk => by simpa using checkEserChk_sound 256 80 64 10 110680464442257309696 0 113187804032455044 0 56593902016227522 1 0 68 0 _ _ _ _ _ _ sp_C_3_eser_10 k (by omega) (by omega))
  have hm := eser_step_sound (p := 8) hes sp_C_3_al sp_C_3_tb (base := fun k => Real.exp (-π * SG3.aR * ((k : ℝ) / 32) ^ 2)) (δ0 := ((365493289 : ℝ) / 10000000000000000000000000000)) (δ1 := ((15130727 : ℝ) / 400000000000000000000000000)) (M0 := (2 : ℝ) ^ 23 / 2 ^ 64 + ((365493289 : ℝ) / 10000000000000000000000000000)) (M1 := (2 : ℝ) ^ 17 / 2 ^ 64 + ((15130727 : ℝ) / 400000000000000000000000000)) (fun k hk => by rw [gtc_eq_base]; exact sp_C_3_phi_8 k (by omega)) (fun k hk => by rw [gtc_eq_base]; exact sp_C_3_phi_9 k (by omega)) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp0.1.1.1 hp0.1.1.2 (by rw [gtc_eq_base]; exact sp_C_3_phi_8 k (by omega))) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp1.1.1.1 hp1.1.1.2 (by rw [gtc_eq_base]; exact sp_C_3_phi_9 k (by omega))) (by positivity) (by positivity) (by positivity) (by positivity) d (by omega)
  rw [← gtc_eq_base SG3.aR 32 10 d]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)]
  have hdR : (d : ℝ) ≤ 67 := by exact_mod_cast hd
  norm_num; linarith only [hdR]
private lemma sp_C_3_phi_11 : ∀ d ≤ 67, |(laneInt 80 sp_C_3_phip_11 sp_C_3_phim_11 d : ℝ) / 2 ^ 64 - gtc SG3.aR (1 / (2 * 32)) 11 ((d : ℝ) / 32)| ≤ ((357820379 : ℝ) / 10000000000000000000000000000) := fun d hd => by
  have hp0 := sp_C_3_pbd_9; have hp1 := sp_C_3_pbd_10; simp only [Bool.and_eq_true] at hp0 hp1
  have hes := checkEserStream_of_forall 80 64 11 129127208515966861312 0 113187804032455044 0 56593902016227522 68 0 sp_C_3_phip_9 sp_C_3_phim_9 sp_C_3_phip_10 sp_C_3_phim_10 sp_C_3_phip_11 sp_C_3_phim_11 (fun k hk => by simpa using checkEserChk_sound 256 80 64 11 129127208515966861312 0 113187804032455044 0 56593902016227522 1 0 68 0 _ _ _ _ _ _ sp_C_3_eser_11 k (by omega) (by omega))
  have hm := eser_step_sound (p := 9) hes sp_C_3_al sp_C_3_tb (base := fun k => Real.exp (-π * SG3.aR * ((k : ℝ) / 32) ^ 2)) (δ0 := ((15130727 : ℝ) / 400000000000000000000000000)) (δ1 := ((1331733 : ℝ) / 39062500000000000000000000)) (M0 := (2 : ℝ) ^ 17 / 2 ^ 64 + ((15130727 : ℝ) / 400000000000000000000000000)) (M1 := (2 : ℝ) ^ 11 / 2 ^ 64 + ((1331733 : ℝ) / 39062500000000000000000000)) (fun k hk => by rw [gtc_eq_base]; exact sp_C_3_phi_9 k (by omega)) (fun k hk => by rw [gtc_eq_base]; exact sp_C_3_phi_10 k (by omega)) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp0.1.1.1 hp0.1.1.2 (by rw [gtc_eq_base]; exact sp_C_3_phi_9 k (by omega))) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp1.1.1.1 hp1.1.1.2 (by rw [gtc_eq_base]; exact sp_C_3_phi_10 k (by omega))) (by positivity) (by positivity) (by positivity) (by positivity) d (by omega)
  rw [← gtc_eq_base SG3.aR 32 11 d]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)]
  have hdR : (d : ℝ) ≤ 67 := by exact_mod_cast hd
  norm_num; linarith only [hdR]
private lemma sp_C_3_Bp_0_sound {j : ℕ} (hj1 : 2048 ≤ j) (hj2 : j < 7168) :
    |(laneInt 80 sp_C_3_Bp_0 sp_C_3_Bm_0 (j - 2048) : ℝ) / 2 ^ 64 - ∑ k ∈ range SG3.len, SG3.cR k * ((if ((((j : ℕ) : ℤ) - ((k * 8 : ℕ) : ℤ)).natAbs) ≤ 67 then gtc SG3.aR (1 / (2 * 32)) 0 (((((j : ℕ) : ℤ) - ((k * 8 : ℕ) : ℤ) : ℤ) : ℝ) / 32) else 0) + (if j + k * 8 ≤ 67 then gtc SG3.aR (1 / (2 * 32)) 0 (((j + k * 8 : ℕ) : ℝ) / 32) else 0))| ≤ ((24404057 : ℝ) / 10000000000000000000) := by
  have hpbd := sp_C_3_pbd_0; simp only [Bool.and_eq_true] at hpbd
  have hjt : 2048 + (j - 2048) = j := by omega
  have hc := spatial_conv_nomir_sound (G := SG3) (Q := 32) (stride := 8) (kStart := 248) (nSub := 633) (D := 67) (j0 := 2048) (lenOut := 5120) (B := 65) (tol := 36893488147419103232) (cs := 256) (chunks := 20) (p := 0) (by omega) (by omega) (by norm_num) (by dsimp [SG3]; omega) (by norm_num) (by norm_num) (by omega) (by norm_num) (fun k _ => by have := cb_lane (by omega) (by norm_num) g3_cp_bd (248 + k); rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun k _ => by have := cb_lane (by omega) (by norm_num) g3_cm_bd (248 + k); rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.1 d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.2 d) (Nat.pow_le_pow_right (by omega) (by omega))) SG3_l1 (by positivity) sp_C_3_phi_0 (fun k hk => by omega) (fun k hk hkl => by dsimp [SG3] at hkl; omega) sp_C_3_conv_0 (j - 2048) (by omega)
  rw [hjt] at hc; exact hc.trans (by push_cast; norm_num)
private lemma sp_C_3_Bp_1_sound {j : ℕ} (hj1 : 2048 ≤ j) (hj2 : j < 7168) :
    |(laneInt 80 sp_C_3_Bp_1 sp_C_3_Bm_1 (j - 2048) : ℝ) / 2 ^ 64 - ∑ k ∈ range SG3.len, SG3.cR k * ((if ((((j : ℕ) : ℤ) - ((k * 8 : ℕ) : ℤ)).natAbs) ≤ 67 then gtc SG3.aR (1 / (2 * 32)) 1 (((((j : ℕ) : ℤ) - ((k * 8 : ℕ) : ℤ) : ℤ) : ℝ) / 32) else 0) + (if j + k * 8 ≤ 67 then gtc SG3.aR (1 / (2 * 32)) 1 (((j + k * 8 : ℕ) : ℝ) / 32) else 0))| ≤ ((25507407 : ℝ) / 25000000000000000000) := by
  have hpbd := sp_C_3_pbd_1; simp only [Bool.and_eq_true] at hpbd
  have hjt : 2048 + (j - 2048) = j := by omega
  have hc := spatial_conv_nomir_sound (G := SG3) (Q := 32) (stride := 8) (kStart := 248) (nSub := 633) (D := 67) (j0 := 2048) (lenOut := 5120) (B := 64) (tol := 36893488147419103232) (cs := 256) (chunks := 20) (p := 1) (by omega) (by omega) (by norm_num) (by dsimp [SG3]; omega) (by norm_num) (by norm_num) (by omega) (by norm_num) (fun k _ => by have := cb_lane (by omega) (by norm_num) g3_cp_bd (248 + k); rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun k _ => by have := cb_lane (by omega) (by norm_num) g3_cm_bd (248 + k); rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.1 d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.2 d) (Nat.pow_le_pow_right (by omega) (by omega))) SG3_l1 (by positivity) sp_C_3_phi_1 (fun k hk => by omega) (fun k hk hkl => by dsimp [SG3] at hkl; omega) sp_C_3_conv_1 (j - 2048) (by omega)
  rw [hjt] at hc; exact hc.trans (by push_cast; norm_num)
private lemma sp_C_3_Bp_2_sound {j : ℕ} (hj1 : 2048 ≤ j) (hj2 : j < 7168) :
    |(laneInt 80 sp_C_3_Bp_2 sp_C_3_Bm_2 (j - 2048) : ℝ) / 2 ^ 64 - ∑ k ∈ range SG3.len, SG3.cR k * ((if ((((j : ℕ) : ℤ) - ((k * 8 : ℕ) : ℤ)).natAbs) ≤ 67 then gtc SG3.aR (1 / (2 * 32)) 2 (((((j : ℕ) : ℤ) - ((k * 8 : ℕ) : ℤ) : ℤ) : ℝ) / 32) else 0) + (if j + k * 8 ≤ 67 then gtc SG3.aR (1 / (2 * 32)) 2 (((j + k * 8 : ℕ) : ℝ) / 32) else 0))| ≤ ((213869739 : ℝ) / 1000000000000000000000) := by
  have hpbd := sp_C_3_pbd_2; simp only [Bool.and_eq_true] at hpbd
  have hjt : 2048 + (j - 2048) = j := by omega
  have hc := spatial_conv_nomir_sound (G := SG3) (Q := 32) (stride := 8) (kStart := 248) (nSub := 633) (D := 67) (j0 := 2048) (lenOut := 5120) (B := 64) (tol := 36893488147419103232) (cs := 256) (chunks := 20) (p := 2) (by omega) (by omega) (by norm_num) (by dsimp [SG3]; omega) (by norm_num) (by norm_num) (by omega) (by norm_num) (fun k _ => by have := cb_lane (by omega) (by norm_num) g3_cp_bd (248 + k); rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun k _ => by have := cb_lane (by omega) (by norm_num) g3_cm_bd (248 + k); rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.1 d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.2 d) (Nat.pow_le_pow_right (by omega) (by omega))) SG3_l1 (by positivity) sp_C_3_phi_2 (fun k hk => by omega) (fun k hk hkl => by dsimp [SG3] at hkl; omega) sp_C_3_conv_2 (j - 2048) (by omega)
  rw [hjt] at hc; exact hc.trans (by push_cast; norm_num)
private lemma sp_C_3_Bp_3_sound {j : ℕ} (hj1 : 2048 ≤ j) (hj2 : j < 7168) :
    |(laneInt 80 sp_C_3_Bp_3 sp_C_3_Bm_3 (j - 2048) : ℝ) / 2 ^ 64 - ∑ k ∈ range SG3.len, SG3.cR k * ((if ((((j : ℕ) : ℤ) - ((k * 8 : ℕ) : ℤ)).natAbs) ≤ 67 then gtc SG3.aR (1 / (2 * 32)) 3 (((((j : ℕ) : ℤ) - ((k * 8 : ℕ) : ℤ) : ℤ) : ℝ) / 32) else 0) + (if j + k * 8 ≤ 67 then gtc SG3.aR (1 / (2 * 32)) 3 (((j + k * 8 : ℕ) : ℝ) / 32) else 0))| ≤ ((303673931 : ℝ) / 10000000000000000000000) := by
  have hpbd := sp_C_3_pbd_3; simp only [Bool.and_eq_true] at hpbd
  have hjt : 2048 + (j - 2048) = j := by omega
  have hc := spatial_conv_nomir_sound (G := SG3) (Q := 32) (stride := 8) (kStart := 248) (nSub := 633) (D := 67) (j0 := 2048) (lenOut := 5120) (B := 64) (tol := 36893488147419103232) (cs := 256) (chunks := 20) (p := 3) (by omega) (by omega) (by norm_num) (by dsimp [SG3]; omega) (by norm_num) (by norm_num) (by omega) (by norm_num) (fun k _ => by have := cb_lane (by omega) (by norm_num) g3_cp_bd (248 + k); rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun k _ => by have := cb_lane (by omega) (by norm_num) g3_cm_bd (248 + k); rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.1 d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.2 d) (Nat.pow_le_pow_right (by omega) (by omega))) SG3_l1 (by positivity) sp_C_3_phi_3 (fun k hk => by omega) (fun k hk hkl => by dsimp [SG3] at hkl; omega) sp_C_3_conv_3 (j - 2048) (by omega)
  rw [hjt] at hc; exact hc.trans (by push_cast; norm_num)
private lemma sp_C_3_Bp_4_sound {j : ℕ} (hj1 : 2048 ≤ j) (hj2 : j < 7168) :
    |(laneInt 80 sp_C_3_Bp_4 sp_C_3_Bm_4 (j - 2048) : ℝ) / 2 ^ 64 - ∑ k ∈ range SG3.len, SG3.cR k * ((if ((((j : ℕ) : ℤ) - ((k * 8 : ℕ) : ℤ)).natAbs) ≤ 67 then gtc SG3.aR (1 / (2 * 32)) 4 (((((j : ℕ) : ℤ) - ((k * 8 : ℕ) : ℤ) : ℤ) : ℝ) / 32) else 0) + (if j + k * 8 ≤ 67 then gtc SG3.aR (1 / (2 * 32)) 4 (((j + k * 8 : ℕ) : ℝ) / 32) else 0))| ≤ ((164566859 : ℝ) / 50000000000000000000000) := by
  have hpbd := sp_C_3_pbd_4; simp only [Bool.and_eq_true] at hpbd
  have hjt : 2048 + (j - 2048) = j := by omega
  have hc := spatial_conv_nomir_sound (G := SG3) (Q := 32) (stride := 8) (kStart := 248) (nSub := 633) (D := 67) (j0 := 2048) (lenOut := 5120) (B := 64) (tol := 36893488147419103232) (cs := 256) (chunks := 20) (p := 4) (by omega) (by omega) (by norm_num) (by dsimp [SG3]; omega) (by norm_num) (by norm_num) (by omega) (by norm_num) (fun k _ => by have := cb_lane (by omega) (by norm_num) g3_cp_bd (248 + k); rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun k _ => by have := cb_lane (by omega) (by norm_num) g3_cm_bd (248 + k); rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.1 d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.2 d) (Nat.pow_le_pow_right (by omega) (by omega))) SG3_l1 (by positivity) sp_C_3_phi_4 (fun k hk => by omega) (fun k hk hkl => by dsimp [SG3] at hkl; omega) sp_C_3_conv_4 (j - 2048) (by omega)
  rw [hjt] at hc; exact hc.trans (by push_cast; norm_num)
private lemma sp_C_3_Bp_5_sound {j : ℕ} (hj1 : 2048 ≤ j) (hj2 : j < 7168) :
    |(laneInt 80 sp_C_3_Bp_5 sp_C_3_Bm_5 (j - 2048) : ℝ) / 2 ^ 64 - ∑ k ∈ range SG3.len, SG3.cR k * ((if ((((j : ℕ) : ℤ) - ((k * 8 : ℕ) : ℤ)).natAbs) ≤ 67 then gtc SG3.aR (1 / (2 * 32)) 5 (((((j : ℕ) : ℤ) - ((k * 8 : ℕ) : ℤ) : ℤ) : ℝ) / 32) else 0) + (if j + k * 8 ≤ 67 then gtc SG3.aR (1 / (2 * 32)) 5 (((j + k * 8 : ℕ) : ℝ) / 32) else 0))| ≤ ((3696297 : ℝ) / 12500000000000000000000) := by
  have hpbd := sp_C_3_pbd_5; simp only [Bool.and_eq_true] at hpbd
  have hjt : 2048 + (j - 2048) = j := by omega
  have hc := spatial_conv_nomir_sound (G := SG3) (Q := 32) (stride := 8) (kStart := 248) (nSub := 633) (D := 67) (j0 := 2048) (lenOut := 5120) (B := 64) (tol := 36893488147419103232) (cs := 256) (chunks := 20) (p := 5) (by omega) (by omega) (by norm_num) (by dsimp [SG3]; omega) (by norm_num) (by norm_num) (by omega) (by norm_num) (fun k _ => by have := cb_lane (by omega) (by norm_num) g3_cp_bd (248 + k); rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun k _ => by have := cb_lane (by omega) (by norm_num) g3_cm_bd (248 + k); rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.1 d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.2 d) (Nat.pow_le_pow_right (by omega) (by omega))) SG3_l1 (by positivity) sp_C_3_phi_5 (fun k hk => by omega) (fun k hk hkl => by dsimp [SG3] at hkl; omega) sp_C_3_conv_5 (j - 2048) (by omega)
  rw [hjt] at hc; exact hc.trans (by push_cast; norm_num)
private lemma sp_C_3_Bp_6_sound {j : ℕ} (hj1 : 2048 ≤ j) (hj2 : j < 7168) :
    |(laneInt 80 sp_C_3_Bp_6 sp_C_3_Bm_6 (j - 2048) : ℝ) / 2 ^ 64 - ∑ k ∈ range SG3.len, SG3.cR k * ((if ((((j : ℕ) : ℤ) - ((k * 8 : ℕ) : ℤ)).natAbs) ≤ 67 then gtc SG3.aR (1 / (2 * 32)) 6 (((((j : ℕ) : ℤ) - ((k * 8 : ℕ) : ℤ) : ℤ) : ℝ) / 32) else 0) + (if j + k * 8 ≤ 67 then gtc SG3.aR (1 / (2 * 32)) 6 (((j + k * 8 : ℕ) : ℝ) / 32) else 0))| ≤ ((10934001 : ℝ) / 400000000000000000000000) := by
  have hpbd := sp_C_3_pbd_6; simp only [Bool.and_eq_true] at hpbd
  have hjt : 2048 + (j - 2048) = j := by omega
  have hc := spatial_conv_nomir_sound (G := SG3) (Q := 32) (stride := 8) (kStart := 248) (nSub := 633) (D := 67) (j0 := 2048) (lenOut := 5120) (B := 64) (tol := 36893488147419103232) (cs := 256) (chunks := 20) (p := 6) (by omega) (by omega) (by norm_num) (by dsimp [SG3]; omega) (by norm_num) (by norm_num) (by omega) (by norm_num) (fun k _ => by have := cb_lane (by omega) (by norm_num) g3_cp_bd (248 + k); rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun k _ => by have := cb_lane (by omega) (by norm_num) g3_cm_bd (248 + k); rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.1 d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.2 d) (Nat.pow_le_pow_right (by omega) (by omega))) SG3_l1 (by positivity) sp_C_3_phi_6 (fun k hk => by omega) (fun k hk hkl => by dsimp [SG3] at hkl; omega) sp_C_3_conv_6 (j - 2048) (by omega)
  rw [hjt] at hc; exact hc.trans (by push_cast; norm_num)
private lemma sp_C_3_Bp_7_sound {j : ℕ} (hj1 : 2048 ≤ j) (hj2 : j < 7168) :
    |(laneInt 80 sp_C_3_Bp_7 sp_C_3_Bm_7 (j - 2048) : ℝ) / 2 ^ 64 - ∑ k ∈ range SG3.len, SG3.cR k * ((if ((((j : ℕ) : ℤ) - ((k * 8 : ℕ) : ℤ)).natAbs) ≤ 67 then gtc SG3.aR (1 / (2 * 32)) 7 (((((j : ℕ) : ℤ) - ((k * 8 : ℕ) : ℤ) : ℤ) : ℝ) / 32) else 0) + (if j + k * 8 ≤ 67 then gtc SG3.aR (1 / (2 * 32)) 7 (((j + k * 8 : ℕ) : ℝ) / 32) else 0))| ≤ ((750490277 : ℝ) / 100000000000000000000000000) := by
  have hpbd := sp_C_3_pbd_7; simp only [Bool.and_eq_true] at hpbd
  have hjt : 2048 + (j - 2048) = j := by omega
  have hc := spatial_conv_nomir_sound (G := SG3) (Q := 32) (stride := 8) (kStart := 248) (nSub := 633) (D := 67) (j0 := 2048) (lenOut := 5120) (B := 64) (tol := 36893488147419103232) (cs := 256) (chunks := 20) (p := 7) (by omega) (by omega) (by norm_num) (by dsimp [SG3]; omega) (by norm_num) (by norm_num) (by omega) (by norm_num) (fun k _ => by have := cb_lane (by omega) (by norm_num) g3_cp_bd (248 + k); rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun k _ => by have := cb_lane (by omega) (by norm_num) g3_cm_bd (248 + k); rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.1 d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.2 d) (Nat.pow_le_pow_right (by omega) (by omega))) SG3_l1 (by positivity) sp_C_3_phi_7 (fun k hk => by omega) (fun k hk hkl => by dsimp [SG3] at hkl; omega) sp_C_3_conv_7 (j - 2048) (by omega)
  rw [hjt] at hc; exact hc.trans (by push_cast; norm_num)
private lemma sp_C_3_Bp_8_sound {j : ℕ} (hj1 : 2048 ≤ j) (hj2 : j < 7168) :
    |(laneInt 80 sp_C_3_Bp_8 sp_C_3_Bm_8 (j - 2048) : ℝ) / 2 ^ 64 - ∑ k ∈ range SG3.len, SG3.cR k * ((if ((((j : ℕ) : ℤ) - ((k * 8 : ℕ) : ℤ)).natAbs) ≤ 67 then gtc SG3.aR (1 / (2 * 32)) 8 (((((j : ℕ) : ℤ) - ((k * 8 : ℕ) : ℤ) : ℤ) : ℝ) / 32) else 0) + (if j + k * 8 ≤ 67 then gtc SG3.aR (1 / (2 * 32)) 8 (((j + k * 8 : ℕ) : ℝ) / 32) else 0))| ≤ ((109167733 : ℝ) / 20000000000000000000000000) := by
  have hpbd := sp_C_3_pbd_8; simp only [Bool.and_eq_true] at hpbd
  have hjt : 2048 + (j - 2048) = j := by omega
  have hc := spatial_conv_nomir_sound (G := SG3) (Q := 32) (stride := 8) (kStart := 248) (nSub := 633) (D := 67) (j0 := 2048) (lenOut := 5120) (B := 64) (tol := 36893488147419103232) (cs := 256) (chunks := 20) (p := 8) (by omega) (by omega) (by norm_num) (by dsimp [SG3]; omega) (by norm_num) (by norm_num) (by omega) (by norm_num) (fun k _ => by have := cb_lane (by omega) (by norm_num) g3_cp_bd (248 + k); rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun k _ => by have := cb_lane (by omega) (by norm_num) g3_cm_bd (248 + k); rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.1 d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.2 d) (Nat.pow_le_pow_right (by omega) (by omega))) SG3_l1 (by positivity) sp_C_3_phi_8 (fun k hk => by omega) (fun k hk hkl => by dsimp [SG3] at hkl; omega) sp_C_3_conv_8 (j - 2048) (by omega)
  rw [hjt] at hc; exact hc.trans (by push_cast; norm_num)
private lemma sp_C_3_Bp_9_sound {j : ℕ} (hj1 : 2048 ≤ j) (hj2 : j < 7168) :
    |(laneInt 80 sp_C_3_Bp_9 sp_C_3_Bm_9 (j - 2048) : ℝ) / 2 ^ 64 - ∑ k ∈ range SG3.len, SG3.cR k * ((if ((((j : ℕ) : ℤ) - ((k * 8 : ℕ) : ℤ)).natAbs) ≤ 67 then gtc SG3.aR (1 / (2 * 32)) 9 (((((j : ℕ) : ℤ) - ((k * 8 : ℕ) : ℤ) : ℤ) : ℝ) / 32) else 0) + (if j + k * 8 ≤ 67 then gtc SG3.aR (1 / (2 * 32)) 9 (((j + k * 8 : ℕ) : ℝ) / 32) else 0))| ≤ ((564538109 : ℝ) / 100000000000000000000000000) := by
  have hpbd := sp_C_3_pbd_9; simp only [Bool.and_eq_true] at hpbd
  have hjt : 2048 + (j - 2048) = j := by omega
  have hc := spatial_conv_nomir_sound (G := SG3) (Q := 32) (stride := 8) (kStart := 248) (nSub := 633) (D := 67) (j0 := 2048) (lenOut := 5120) (B := 64) (tol := 36893488147419103232) (cs := 256) (chunks := 20) (p := 9) (by omega) (by omega) (by norm_num) (by dsimp [SG3]; omega) (by norm_num) (by norm_num) (by omega) (by norm_num) (fun k _ => by have := cb_lane (by omega) (by norm_num) g3_cp_bd (248 + k); rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun k _ => by have := cb_lane (by omega) (by norm_num) g3_cm_bd (248 + k); rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.1 d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.2 d) (Nat.pow_le_pow_right (by omega) (by omega))) SG3_l1 (by positivity) sp_C_3_phi_9 (fun k hk => by omega) (fun k hk hkl => by dsimp [SG3] at hkl; omega) sp_C_3_conv_9 (j - 2048) (by omega)
  rw [hjt] at hc; exact hc.trans (by push_cast; norm_num)
private lemma sp_C_3_Bp_10_sound {j : ℕ} (hj1 : 2048 ≤ j) (hj2 : j < 7168) :
    |(laneInt 80 sp_C_3_Bp_10 sp_C_3_Bm_10 (j - 2048) : ℝ) / 2 ^ 64 - ∑ k ∈ range SG3.len, SG3.cR k * ((if ((((j : ℕ) : ℤ) - ((k * 8 : ℕ) : ℤ)).natAbs) ≤ 67 then gtc SG3.aR (1 / (2 * 32)) 10 (((((j : ℕ) : ℤ) - ((k * 8 : ℕ) : ℤ) : ℤ) : ℝ) / 32) else 0) + (if j + k * 8 ≤ 67 then gtc SG3.aR (1 / (2 * 32)) 10 (((j + k * 8 : ℕ) : ℝ) / 32) else 0))| ≤ ((509874461 : ℝ) / 100000000000000000000000000) := by
  have hpbd := sp_C_3_pbd_10; simp only [Bool.and_eq_true] at hpbd
  have hjt : 2048 + (j - 2048) = j := by omega
  have hc := spatial_conv_nomir_sound (G := SG3) (Q := 32) (stride := 8) (kStart := 248) (nSub := 633) (D := 67) (j0 := 2048) (lenOut := 5120) (B := 64) (tol := 36893488147419103232) (cs := 256) (chunks := 20) (p := 10) (by omega) (by omega) (by norm_num) (by dsimp [SG3]; omega) (by norm_num) (by norm_num) (by omega) (by norm_num) (fun k _ => by have := cb_lane (by omega) (by norm_num) g3_cp_bd (248 + k); rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun k _ => by have := cb_lane (by omega) (by norm_num) g3_cm_bd (248 + k); rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.1 d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.2 d) (Nat.pow_le_pow_right (by omega) (by omega))) SG3_l1 (by positivity) sp_C_3_phi_10 (fun k hk => by omega) (fun k hk hkl => by dsimp [SG3] at hkl; omega) sp_C_3_conv_10 (j - 2048) (by omega)
  rw [hjt] at hc; exact hc.trans (by push_cast; norm_num)
private lemma sp_C_3_Bp_11_sound {j : ℕ} (hj1 : 2048 ≤ j) (hj2 : j < 7168) :
    |(laneInt 80 sp_C_3_Bp_11 sp_C_3_Bm_11 (j - 2048) : ℝ) / 2 ^ 64 - ∑ k ∈ range SG3.len, SG3.cR k * ((if ((((j : ℕ) : ℤ) - ((k * 8 : ℕ) : ℤ)).natAbs) ≤ 67 then gtc SG3.aR (1 / (2 * 32)) 11 (((((j : ℕ) : ℤ) - ((k * 8 : ℕ) : ℤ) : ℤ) : ℝ) / 32) else 0) + (if j + k * 8 ≤ 67 then gtc SG3.aR (1 / (2 * 32)) 11 (((j + k * 8 : ℕ) : ℝ) / 32) else 0))| ≤ ((534607321 : ℝ) / 100000000000000000000000000) := by
  have hpbd := sp_C_3_pbd_11; simp only [Bool.and_eq_true] at hpbd
  have hjt : 2048 + (j - 2048) = j := by omega
  have hc := spatial_conv_nomir_sound (G := SG3) (Q := 32) (stride := 8) (kStart := 248) (nSub := 633) (D := 67) (j0 := 2048) (lenOut := 5120) (B := 64) (tol := 36893488147419103232) (cs := 256) (chunks := 20) (p := 11) (by omega) (by omega) (by norm_num) (by dsimp [SG3]; omega) (by norm_num) (by norm_num) (by omega) (by norm_num) (fun k _ => by have := cb_lane (by omega) (by norm_num) g3_cp_bd (248 + k); rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun k _ => by have := cb_lane (by omega) (by norm_num) g3_cm_bd (248 + k); rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.1 d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.2 d) (Nat.pow_le_pow_right (by omega) (by omega))) SG3_l1 (by positivity) sp_C_3_phi_11 (fun k hk => by omega) (fun k hk hkl => by dsimp [SG3] at hkl; omega) sp_C_3_conv_11 (j - 2048) (by omega)
  rw [hjt] at hc; exact hc.trans (by push_cast; norm_num)
theorem sp_C_3_sound {j : ℕ} (hj1 : 2048 ≤ j) (hj2 : j < 7168) {u : ℝ} (hu : |u| ≤ 1) :
    |SG3.spatial ((j : ℝ) / 32 + u / (2 * 32)) -
      ∑ p ∈ range (11 + 1), (laneInt 80 (sp_C_3_BpFn p) (sp_C_3_BmFn p) (j - 2048) : ℝ) / 2 ^ 64 * u ^ p| ≤ ((227168607 : ℝ) / 625000000000000000) := by
  have hBp_all : ∀ p ≤ 11, |(laneInt 80 (sp_C_3_BpFn p) (sp_C_3_BmFn p) (j - 2048) : ℝ) / 2 ^ 64 - ∑ k ∈ range SG3.len, SG3.cR k * ((if ((((j : ℕ) : ℤ) - ((k * 8 : ℕ) : ℤ)).natAbs) ≤ 67 then gtc SG3.aR (1 / (2 * 32)) p (((((j : ℕ) : ℤ) - ((k * 8 : ℕ) : ℤ) : ℤ) : ℝ) / 32) else 0) + (if j + k * 8 ≤ 67 then gtc SG3.aR (1 / (2 * 32)) p (((j + k * 8 : ℕ) : ℝ) / 32) else 0))| ≤ (fun p => match p with | 0 => (((24404057 : ℝ) / 10000000000000000000)) | 1 => (((25507407 : ℝ) / 25000000000000000000)) | 2 => (((213869739 : ℝ) / 1000000000000000000000)) | 3 => (((303673931 : ℝ) / 10000000000000000000000)) | 4 => (((164566859 : ℝ) / 50000000000000000000000)) | 5 => (((3696297 : ℝ) / 12500000000000000000000)) | 6 => (((10934001 : ℝ) / 400000000000000000000000)) | 7 => (((750490277 : ℝ) / 100000000000000000000000000)) | 8 => (((109167733 : ℝ) / 20000000000000000000000000)) | 9 => (((564538109 : ℝ) / 100000000000000000000000000)) | 10 => (((509874461 : ℝ) / 100000000000000000000000000)) | 11 => (((534607321 : ℝ) / 100000000000000000000000000)) | _ => 0) p := by
    intro p hp; match p with
    | 0 => exact sp_C_3_Bp_0_sound hj1 hj2
    | 1 => exact sp_C_3_Bp_1_sound hj1 hj2
    | 2 => exact sp_C_3_Bp_2_sound hj1 hj2
    | 3 => exact sp_C_3_Bp_3_sound hj1 hj2
    | 4 => exact sp_C_3_Bp_4_sound hj1 hj2
    | 5 => exact sp_C_3_Bp_5_sound hj1 hj2
    | 6 => exact sp_C_3_Bp_6_sound hj1 hj2
    | 7 => exact sp_C_3_Bp_7_sound hj1 hj2
    | 8 => exact sp_C_3_Bp_8_sound hj1 hj2
    | 9 => exact sp_C_3_Bp_9_sound hj1 hj2
    | 10 => exact sp_C_3_Bp_10_sound hj1 hj2
    | 11 => exact sp_C_3_Bp_11_sound hj1 hj2
    | _ + 12 => omega
  have hpi := pi_bounds
  have hgt := group_spatial_taylor (G := SG3) (Q := 32) (stride := 8) (D := 67) (m := 11) (η := 1 / (2 * 32)) (A := ((207109 : ℝ) / 500000)) (B := ((30683 : ℝ) / 20000000)) rfl (by omega) (by omega) (by norm_num [SG3]) (by positivity) (by norm_num) (by simp only [SG3, SGroup.aR]; push_cast; linarith only [hpi.2]) (by simp only [SG3, SGroup.aR]; push_cast; linarith only [hpi.2]) SG3_l1 hBp_all hu
  have hec : ecoef ((207109 : ℝ) / 500000) ((30683 : ℝ) / 20000000) (11 + 1) ≤ ((7296451 : ℝ) / 50000000000000000000) := by
    simpa using ecoef_le_of_rat ((207109 : ℚ) / 500000) ((30683 : ℚ) / 20000000) ((7296451 : ℚ) / 50000000000000000000) (11 + 1) (by decide +kernel)
  have ht := exp_pi_le (by omega : 0 < 2048) (by positivity : 0 < 12500000000000000) c_sp_C_3_tail
  have ht' : Real.exp (-π * SG3.aR * ((67 + 1 : ℝ) / 32 - 1 / (2 * 32)) ^ 2) ≤ ((13537 : ℝ) / 12500000000000000) := by
    push_cast at ht
    rw [show -π * SG3.aR * ((67 + 1 : ℝ) / 32 - 1 / (2 * 32)) ^ 2 = π * ((((-18225) : ℝ) / 2048)) by simp [SG3, SGroup.aR]; ring]
    exact ht
  rw [show u / (2 * (32 : ℝ)) = 1 / (2 * 32) * u by ring]
  refine hgt.trans ?_
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  push_cast; linarith only [hec, ht']

end SignUnc.Swar
