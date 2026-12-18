module

public import SignUnc.SwarUpperBase
public import SUCert.SwarSp_B_5
import SignUnc.SwarUpperSp_B_7

@[expose] public section

namespace SignUnc.Swar

open Finset BigOperators Real SignUnc SignUnc.Chk Ival.Ball

private lemma gtc_eq_base (a QR : ℝ) (p d : ℕ) :
    Real.exp (-π * a * ((d : ℝ) / QR) ^ 2) *
      ecoef (((0 + (d : ℤ) : ℤ) : ℝ) * (-2 * π * a * (1 / (2 * QR)) / QR)) (-π * a * (1 / (2 * QR)) ^ 2) p =
    gtc a (1 / (2 * QR)) p ((d : ℝ) / QR) := by
  unfold gtc; refine congrArg _ (congrArg (fun x => ecoef x _ _) ?_); push_cast; ring

noncomputable def sp_B_5_BpFn : ℕ → ℕ | 0 => sp_B_5_Bp_0 | 1 => sp_B_5_Bp_1 | 2 => sp_B_5_Bp_2 | 3 => sp_B_5_Bp_3 | 4 => sp_B_5_Bp_4 | 5 => sp_B_5_Bp_5 | 6 => sp_B_5_Bp_6 | 7 => sp_B_5_Bp_7 | 8 => sp_B_5_Bp_8 | 9 => sp_B_5_Bp_9 | 10 => sp_B_5_Bp_10 | 11 => sp_B_5_Bp_11 | _ => 0
noncomputable def sp_B_5_BmFn : ℕ → ℕ | 0 => sp_B_5_Bm_0 | 1 => sp_B_5_Bm_1 | 2 => sp_B_5_Bm_2 | 3 => sp_B_5_Bm_3 | 4 => sp_B_5_Bm_4 | 5 => sp_B_5_Bm_5 | 6 => sp_B_5_Bm_6 | 7 => sp_B_5_Bm_7 | 8 => sp_B_5_Bm_8 | 9 => sp_B_5_Bm_9 | 10 => sp_B_5_Bm_10 | 11 => sp_B_5_Bm_11 | _ => 0
lemma sp_B_5_B_bd (p t : ℕ) : lane 80 (sp_B_5_BpFn p) t < 2 ^ 74 ∧ lane 80 (sp_B_5_BmFn p) t < 2 ^ 74 := by
  match p with
  | 0 => have h := sp_B_5_pbd_0; simp only [Bool.and_eq_true] at h; exact ⟨lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.1.2 t) (Nat.pow_le_pow_right (by omega) (by omega)), lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.2 t) (Nat.pow_le_pow_right (by omega) (by omega))⟩
  | 1 => have h := sp_B_5_pbd_1; simp only [Bool.and_eq_true] at h; exact ⟨lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.1.2 t) (Nat.pow_le_pow_right (by omega) (by omega)), lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.2 t) (Nat.pow_le_pow_right (by omega) (by omega))⟩
  | 2 => have h := sp_B_5_pbd_2; simp only [Bool.and_eq_true] at h; exact ⟨lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.1.2 t) (Nat.pow_le_pow_right (by omega) (by omega)), lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.2 t) (Nat.pow_le_pow_right (by omega) (by omega))⟩
  | 3 => have h := sp_B_5_pbd_3; simp only [Bool.and_eq_true] at h; exact ⟨lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.1.2 t) (Nat.pow_le_pow_right (by omega) (by omega)), lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.2 t) (Nat.pow_le_pow_right (by omega) (by omega))⟩
  | 4 => have h := sp_B_5_pbd_4; simp only [Bool.and_eq_true] at h; exact ⟨lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.1.2 t) (Nat.pow_le_pow_right (by omega) (by omega)), lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.2 t) (Nat.pow_le_pow_right (by omega) (by omega))⟩
  | 5 => have h := sp_B_5_pbd_5; simp only [Bool.and_eq_true] at h; exact ⟨lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.1.2 t) (Nat.pow_le_pow_right (by omega) (by omega)), lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.2 t) (Nat.pow_le_pow_right (by omega) (by omega))⟩
  | 6 => have h := sp_B_5_pbd_6; simp only [Bool.and_eq_true] at h; exact ⟨lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.1.2 t) (Nat.pow_le_pow_right (by omega) (by omega)), lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.2 t) (Nat.pow_le_pow_right (by omega) (by omega))⟩
  | 7 => have h := sp_B_5_pbd_7; simp only [Bool.and_eq_true] at h; exact ⟨lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.1.2 t) (Nat.pow_le_pow_right (by omega) (by omega)), lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.2 t) (Nat.pow_le_pow_right (by omega) (by omega))⟩
  | 8 => have h := sp_B_5_pbd_8; simp only [Bool.and_eq_true] at h; exact ⟨lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.1.2 t) (Nat.pow_le_pow_right (by omega) (by omega)), lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.2 t) (Nat.pow_le_pow_right (by omega) (by omega))⟩
  | 9 => have h := sp_B_5_pbd_9; simp only [Bool.and_eq_true] at h; exact ⟨lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.1.2 t) (Nat.pow_le_pow_right (by omega) (by omega)), lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.2 t) (Nat.pow_le_pow_right (by omega) (by omega))⟩
  | 10 => have h := sp_B_5_pbd_10; simp only [Bool.and_eq_true] at h; exact ⟨lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.1.2 t) (Nat.pow_le_pow_right (by omega) (by omega)), lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.2 t) (Nat.pow_le_pow_right (by omega) (by omega))⟩
  | 11 => have h := sp_B_5_pbd_11; simp only [Bool.and_eq_true] at h; exact ⟨lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.1.2 t) (Nat.pow_le_pow_right (by omega) (by omega)), lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.2 t) (Nat.pow_le_pow_right (by omega) (by omega))⟩
  | _ + 12 => simp [sp_B_5_BpFn, sp_B_5_BmFn, lane_zero]
private lemma sp_B_5_phi0_sound : ∀ d ≤ 68, |(lane 80 sp_B_5_phip_0 d : ℝ) / 2 ^ 64 - Real.exp (-π * SG5.aR * ((d : ℝ) / 64) ^ 2)| ≤ ((171715941 : ℝ) / 10000000000000000000000) := by
  have hrec := sp_B_5_rec; simp only [Bool.and_eq_true, beq_iff_eq] at hrec
  have hd0 := exp_pi_near (by omega : 0 < 512) c_sp_B_5_d0
  have hw := exp_pi_near (by omega : 0 < 256) c_sp_B_5_w
  have hdw := checkScaleConstW_of_forall 80 80 18221751824408159412 0 64 36893488147419103232 68 _ 0 _ 0 (fun j hj => by simpa using checkScaleConstChk_sound 256 80 80 18221751824408159412 0 64 36893488147419103232 1 0 68 _ 0 _ 0 hrec.1.2 j (by omega) (by omega))
  have hew := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 68 _ 0 _ 0 _ 0 (fun j hj => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 1 0 68 _ 0 _ 0 _ 0 hrec.2 j (by omega) (by omega))
  have her := exp_rec_cert_sound (W := 80) (P := 64) (N := 68) (tol := 36893488147419103232) (c := SG5.aR) (y0 := 0) (Δ := 1 / 64) (e0 := 16 / 2 ^ 64) (ew := 16 / 2 ^ 64) (by norm_num [SG5, SGroup.aR]) (by norm_num) (by norm_num) (by positivity) (by positivity) (by rw [hrec.1.1.1]; norm_num) (by rw [hrec.1.1.2]; convert hd0 using 3; simp [SG5, SGroup.aR]; ring) (by convert hw using 3; simp [SG5, SGroup.aR]; ring) hdw hew (by norm_num) (by norm_num)
  intro d hd; have h := her d hd; rw [zero_add, show (d : ℝ) * (1 / 64) = (d : ℝ) / 64 by ring] at h
  exact h.trans (by (have hdR : (d : ℝ) ≤ 68 := by exact_mod_cast hd); push_cast; linarith only [hdR])
private lemma sp_B_5_al : |(((0 : ℤ) - 113187804032455044 : ℤ) : ℝ) / 2 ^ 64 - (-2 * π * SG5.aR * (1 / (2 * 64)) / 64)| ≤ 16 / 2 ^ 64 := by
  have h := pi_mul_near (by omega : 0 < 512) c_sp_B_5_al; convert h using 2; simp [SG5, SGroup.aR]; ring
private lemma sp_B_5_tb : |(((0 : ℤ) - 56593902016227522 : ℤ) : ℝ) / 2 ^ 64 - 2 * (-π * SG5.aR * (1 / (2 * 64)) ^ 2)| ≤ 16 / 2 ^ 64 := by
  have h := pi_mul_near (by omega : 0 < 1024) c_sp_B_5_tb; convert h using 2; simp [SG5, SGroup.aR]; ring
private lemma sp_B_5_phi_0 : ∀ d ≤ 68, |(laneInt 80 sp_B_5_phip_0 sp_B_5_phim_0 d : ℝ) / 2 ^ 64 - gtc SG5.aR (1 / (2 * 64)) 0 ((d : ℝ) / 64)| ≤ ((171715941 : ℝ) / 10000000000000000000000) := fun d hd => by
  simpa [gtc, sp_B_5_phim_0, laneInt, lane_zero] using sp_B_5_phi0_sound d hd
private lemma sp_B_5_phi_1 : ∀ d ≤ 68, |(laneInt 80 sp_B_5_phip_1 sp_B_5_phim_1 d : ℝ) / 2 ^ 64 - gtc SG5.aR (1 / (2 * 64)) 1 ((d : ℝ) / 64)| ≤ ((364139659 : ℝ) / 50000000000000000000000) := fun d hd => by
  have hpbd0 := sp_B_5_pbd_0; simp only [Bool.and_eq_true] at hpbd0
  have hes1 := checkEserStream_of_forall 80 64 1 36893488147419103232 0 113187804032455044 0 0 69 0 0 0 sp_B_5_phip_0 0 sp_B_5_phip_1 sp_B_5_phim_1 (fun k hk => by simpa using checkEserChk_sound 256 80 64 1 36893488147419103232 0 113187804032455044 0 0 1 0 69 0 0 0 _ _ _ _ sp_B_5_eser_1 k (by omega) (by omega))
  have hm := mul_idx_scale_sound (by omega : 0 < 1) hes1 sp_B_5_al (u := fun k => gtc SG5.aR (1 / (2 * 64)) 0 ((k : ℝ) / 64)) (δu := ((171715941 : ℝ) / 10000000000000000000000)) (Mu := (2 : ℝ) ^ 65 / 2 ^ 64 + ((171715941 : ℝ) / 10000000000000000000000)) (fun k hk => by simpa [sp_B_5_phim_0] using sp_B_5_phi_0 k (by omega)) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hpbd0.1.1.1 hpbd0.1.1.2 (sp_B_5_phi_0 k (by omega))) (by positivity) (by positivity) d (by omega)
  rw [show gtc SG5.aR (1 / (2 * 64)) 1 ((d : ℝ) / 64) = ((0 + (d : ℤ) : ℤ) : ℝ) * (-2 * π * SG5.aR * (1 / (2 * 64)) / 64) * gtc SG5.aR (1 / (2 * 64)) 0 ((d : ℝ) / 64) / (1 : ℕ) by simp [gtc]; ring]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)]
  have hdR : (d : ℝ) ≤ 68 := by exact_mod_cast hd
  norm_num; linarith only [hdR]
private lemma sp_B_5_phi_2 : ∀ d ≤ 68, |(laneInt 80 sp_B_5_phip_2 sp_B_5_phim_2 d : ℝ) / 2 ^ 64 - gtc SG5.aR (1 / (2 * 64)) 2 ((d : ℝ) / 64)| ≤ ((154845203 : ℝ) / 100000000000000000000000) := fun d hd => by
  have hp0 := sp_B_5_pbd_0; have hp1 := sp_B_5_pbd_1; simp only [Bool.and_eq_true] at hp0 hp1
  have hes := checkEserStream_of_forall 80 64 2 36893488147419103232 0 113187804032455044 0 56593902016227522 69 0 sp_B_5_phip_0 sp_B_5_phim_0 sp_B_5_phip_1 sp_B_5_phim_1 sp_B_5_phip_2 sp_B_5_phim_2 (fun k hk => by simpa using checkEserChk_sound 256 80 64 2 36893488147419103232 0 113187804032455044 0 56593902016227522 1 0 69 0 _ _ _ _ _ _ sp_B_5_eser_2 k (by omega) (by omega))
  have hm := eser_step_sound (p := 0) hes sp_B_5_al sp_B_5_tb (base := fun k => Real.exp (-π * SG5.aR * ((k : ℝ) / 64) ^ 2)) (δ0 := ((171715941 : ℝ) / 10000000000000000000000)) (δ1 := ((364139659 : ℝ) / 50000000000000000000000)) (M0 := (2 : ℝ) ^ 65 / 2 ^ 64 + ((171715941 : ℝ) / 10000000000000000000000)) (M1 := (2 : ℝ) ^ 60 / 2 ^ 64 + ((364139659 : ℝ) / 50000000000000000000000)) (fun k hk => by rw [gtc_eq_base]; exact sp_B_5_phi_0 k (by omega)) (fun k hk => by rw [gtc_eq_base]; exact sp_B_5_phi_1 k (by omega)) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp0.1.1.1 hp0.1.1.2 (by rw [gtc_eq_base]; exact sp_B_5_phi_0 k (by omega))) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp1.1.1.1 hp1.1.1.2 (by rw [gtc_eq_base]; exact sp_B_5_phi_1 k (by omega))) (by positivity) (by positivity) (by positivity) (by positivity) d (by omega)
  rw [← gtc_eq_base SG5.aR 64 2 d]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)]
  have hdR : (d : ℝ) ≤ 68 := by exact_mod_cast hd
  norm_num; linarith only [hdR]
private lemma sp_B_5_phi_3 : ∀ d ≤ 68, |(laneInt 80 sp_B_5_phip_3 sp_B_5_phim_3 d : ℝ) / 2 ^ 64 - gtc SG5.aR (1 / (2 * 64)) 3 ((d : ℝ) / 64)| ≤ ((55729649 : ℝ) / 250000000000000000000000) := fun d hd => by
  have hp0 := sp_B_5_pbd_1; have hp1 := sp_B_5_pbd_2; simp only [Bool.and_eq_true] at hp0 hp1
  have hes := checkEserStream_of_forall 80 64 3 55340232221128654848 0 113187804032455044 0 56593902016227522 69 0 sp_B_5_phip_1 sp_B_5_phim_1 sp_B_5_phip_2 sp_B_5_phim_2 sp_B_5_phip_3 sp_B_5_phim_3 (fun k hk => by simpa using checkEserChk_sound 256 80 64 3 55340232221128654848 0 113187804032455044 0 56593902016227522 1 0 69 0 _ _ _ _ _ _ sp_B_5_eser_3 k (by omega) (by omega))
  have hm := eser_step_sound (p := 1) hes sp_B_5_al sp_B_5_tb (base := fun k => Real.exp (-π * SG5.aR * ((k : ℝ) / 64) ^ 2)) (δ0 := ((364139659 : ℝ) / 50000000000000000000000)) (δ1 := ((154845203 : ℝ) / 100000000000000000000000)) (M0 := (2 : ℝ) ^ 60 / 2 ^ 64 + ((364139659 : ℝ) / 50000000000000000000000)) (M1 := (2 : ℝ) ^ 55 / 2 ^ 64 + ((154845203 : ℝ) / 100000000000000000000000)) (fun k hk => by rw [gtc_eq_base]; exact sp_B_5_phi_1 k (by omega)) (fun k hk => by rw [gtc_eq_base]; exact sp_B_5_phi_2 k (by omega)) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp0.1.1.1 hp0.1.1.2 (by rw [gtc_eq_base]; exact sp_B_5_phi_1 k (by omega))) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp1.1.1.1 hp1.1.1.2 (by rw [gtc_eq_base]; exact sp_B_5_phi_2 k (by omega))) (by positivity) (by positivity) (by positivity) (by positivity) d (by omega)
  rw [← gtc_eq_base SG5.aR 64 3 d]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)]
  have hdR : (d : ℝ) ≤ 68 := by exact_mod_cast hd
  norm_num; linarith only [hdR]
private lemma sp_B_5_phi_4 : ∀ d ≤ 68, |(laneInt 80 sp_B_5_phip_4 sp_B_5_phim_4 d : ℝ) / 2 ^ 64 - gtc SG5.aR (1 / (2 * 64)) 4 ((d : ℝ) / 64)| ≤ ((244824223 : ℝ) / 10000000000000000000000000) := fun d hd => by
  have hp0 := sp_B_5_pbd_2; have hp1 := sp_B_5_pbd_3; simp only [Bool.and_eq_true] at hp0 hp1
  have hes := checkEserStream_of_forall 80 64 4 55340232221128654848 0 113187804032455044 0 56593902016227522 69 0 sp_B_5_phip_2 sp_B_5_phim_2 sp_B_5_phip_3 sp_B_5_phim_3 sp_B_5_phip_4 sp_B_5_phim_4 (fun k hk => by simpa using checkEserChk_sound 256 80 64 4 55340232221128654848 0 113187804032455044 0 56593902016227522 1 0 69 0 _ _ _ _ _ _ sp_B_5_eser_4 k (by omega) (by omega))
  have hm := eser_step_sound (p := 2) hes sp_B_5_al sp_B_5_tb (base := fun k => Real.exp (-π * SG5.aR * ((k : ℝ) / 64) ^ 2)) (δ0 := ((154845203 : ℝ) / 100000000000000000000000)) (δ1 := ((55729649 : ℝ) / 250000000000000000000000)) (M0 := (2 : ℝ) ^ 55 / 2 ^ 64 + ((154845203 : ℝ) / 100000000000000000000000)) (M1 := (2 : ℝ) ^ 50 / 2 ^ 64 + ((55729649 : ℝ) / 250000000000000000000000)) (fun k hk => by rw [gtc_eq_base]; exact sp_B_5_phi_2 k (by omega)) (fun k hk => by rw [gtc_eq_base]; exact sp_B_5_phi_3 k (by omega)) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp0.1.1.1 hp0.1.1.2 (by rw [gtc_eq_base]; exact sp_B_5_phi_2 k (by omega))) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp1.1.1.1 hp1.1.1.2 (by rw [gtc_eq_base]; exact sp_B_5_phi_3 k (by omega))) (by positivity) (by positivity) (by positivity) (by positivity) d (by omega)
  rw [← gtc_eq_base SG5.aR 64 4 d]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)]
  have hdR : (d : ℝ) ≤ 68 := by exact_mod_cast hd
  norm_num; linarith only [hdR]
private lemma sp_B_5_phi_5 : ∀ d ≤ 68, |(laneInt 80 sp_B_5_phip_5 sp_B_5_phim_5 d : ℝ) / 2 ^ 64 - gtc SG5.aR (1 / (2 * 64)) 5 ((d : ℝ) / 64)| ≤ ((55580127 : ℝ) / 25000000000000000000000000) := fun d hd => by
  have hp0 := sp_B_5_pbd_3; have hp1 := sp_B_5_pbd_4; simp only [Bool.and_eq_true] at hp0 hp1
  have hes := checkEserStream_of_forall 80 64 5 73786976294838206464 0 113187804032455044 0 56593902016227522 69 0 sp_B_5_phip_3 sp_B_5_phim_3 sp_B_5_phip_4 sp_B_5_phim_4 sp_B_5_phip_5 sp_B_5_phim_5 (fun k hk => by simpa using checkEserChk_sound 256 80 64 5 73786976294838206464 0 113187804032455044 0 56593902016227522 1 0 69 0 _ _ _ _ _ _ sp_B_5_eser_5 k (by omega) (by omega))
  have hm := eser_step_sound (p := 3) hes sp_B_5_al sp_B_5_tb (base := fun k => Real.exp (-π * SG5.aR * ((k : ℝ) / 64) ^ 2)) (δ0 := ((55729649 : ℝ) / 250000000000000000000000)) (δ1 := ((244824223 : ℝ) / 10000000000000000000000000)) (M0 := (2 : ℝ) ^ 50 / 2 ^ 64 + ((55729649 : ℝ) / 250000000000000000000000)) (M1 := (2 : ℝ) ^ 45 / 2 ^ 64 + ((244824223 : ℝ) / 10000000000000000000000000)) (fun k hk => by rw [gtc_eq_base]; exact sp_B_5_phi_3 k (by omega)) (fun k hk => by rw [gtc_eq_base]; exact sp_B_5_phi_4 k (by omega)) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp0.1.1.1 hp0.1.1.2 (by rw [gtc_eq_base]; exact sp_B_5_phi_3 k (by omega))) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp1.1.1.1 hp1.1.1.2 (by rw [gtc_eq_base]; exact sp_B_5_phi_4 k (by omega))) (by positivity) (by positivity) (by positivity) (by positivity) d (by omega)
  rw [← gtc_eq_base SG5.aR 64 5 d]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)]
  have hdR : (d : ℝ) ≤ 68 := by exact_mod_cast hd
  norm_num; linarith only [hdR]
private lemma sp_B_5_phi_6 : ∀ d ≤ 68, |(laneInt 80 sp_B_5_phip_6 sp_B_5_phim_6 d : ℝ) / 2 ^ 64 - gtc SG5.aR (1 / (2 * 64)) 6 ((d : ℝ) / 64)| ≤ ((203261873 : ℝ) / 1000000000000000000000000000) := fun d hd => by
  have hp0 := sp_B_5_pbd_4; have hp1 := sp_B_5_pbd_5; simp only [Bool.and_eq_true] at hp0 hp1
  have hes := checkEserStream_of_forall 80 64 6 73786976294838206464 0 113187804032455044 0 56593902016227522 69 0 sp_B_5_phip_4 sp_B_5_phim_4 sp_B_5_phip_5 sp_B_5_phim_5 sp_B_5_phip_6 sp_B_5_phim_6 (fun k hk => by simpa using checkEserChk_sound 256 80 64 6 73786976294838206464 0 113187804032455044 0 56593902016227522 1 0 69 0 _ _ _ _ _ _ sp_B_5_eser_6 k (by omega) (by omega))
  have hm := eser_step_sound (p := 4) hes sp_B_5_al sp_B_5_tb (base := fun k => Real.exp (-π * SG5.aR * ((k : ℝ) / 64) ^ 2)) (δ0 := ((244824223 : ℝ) / 10000000000000000000000000)) (δ1 := ((55580127 : ℝ) / 25000000000000000000000000)) (M0 := (2 : ℝ) ^ 45 / 2 ^ 64 + ((244824223 : ℝ) / 10000000000000000000000000)) (M1 := (2 : ℝ) ^ 39 / 2 ^ 64 + ((55580127 : ℝ) / 25000000000000000000000000)) (fun k hk => by rw [gtc_eq_base]; exact sp_B_5_phi_4 k (by omega)) (fun k hk => by rw [gtc_eq_base]; exact sp_B_5_phi_5 k (by omega)) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp0.1.1.1 hp0.1.1.2 (by rw [gtc_eq_base]; exact sp_B_5_phi_4 k (by omega))) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp1.1.1.1 hp1.1.1.2 (by rw [gtc_eq_base]; exact sp_B_5_phi_5 k (by omega))) (by positivity) (by positivity) (by positivity) (by positivity) d (by omega)
  rw [← gtc_eq_base SG5.aR 64 6 d]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)]
  have hdR : (d : ℝ) ≤ 68 := by exact_mod_cast hd
  norm_num; linarith only [hdR]
private lemma sp_B_5_phi_7 : ∀ d ≤ 68, |(laneInt 80 sp_B_5_phip_7 sp_B_5_phim_7 d : ℝ) / 2 ^ 64 - gtc SG5.aR (1 / (2 * 64)) 7 ((d : ℝ) / 64)| ≤ ((518115543 : ℝ) / 10000000000000000000000000000) := fun d hd => by
  have hp0 := sp_B_5_pbd_5; have hp1 := sp_B_5_pbd_6; simp only [Bool.and_eq_true] at hp0 hp1
  have hes := checkEserStream_of_forall 80 64 7 92233720368547758080 0 113187804032455044 0 56593902016227522 69 0 sp_B_5_phip_5 sp_B_5_phim_5 sp_B_5_phip_6 sp_B_5_phim_6 sp_B_5_phip_7 sp_B_5_phim_7 (fun k hk => by simpa using checkEserChk_sound 256 80 64 7 92233720368547758080 0 113187804032455044 0 56593902016227522 1 0 69 0 _ _ _ _ _ _ sp_B_5_eser_7 k (by omega) (by omega))
  have hm := eser_step_sound (p := 5) hes sp_B_5_al sp_B_5_tb (base := fun k => Real.exp (-π * SG5.aR * ((k : ℝ) / 64) ^ 2)) (δ0 := ((55580127 : ℝ) / 25000000000000000000000000)) (δ1 := ((203261873 : ℝ) / 1000000000000000000000000000)) (M0 := (2 : ℝ) ^ 39 / 2 ^ 64 + ((55580127 : ℝ) / 25000000000000000000000000)) (M1 := (2 : ℝ) ^ 34 / 2 ^ 64 + ((203261873 : ℝ) / 1000000000000000000000000000)) (fun k hk => by rw [gtc_eq_base]; exact sp_B_5_phi_5 k (by omega)) (fun k hk => by rw [gtc_eq_base]; exact sp_B_5_phi_6 k (by omega)) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp0.1.1.1 hp0.1.1.2 (by rw [gtc_eq_base]; exact sp_B_5_phi_5 k (by omega))) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp1.1.1.1 hp1.1.1.2 (by rw [gtc_eq_base]; exact sp_B_5_phi_6 k (by omega))) (by positivity) (by positivity) (by positivity) (by positivity) d (by omega)
  rw [← gtc_eq_base SG5.aR 64 7 d]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)]
  have hdR : (d : ℝ) ≤ 68 := by exact_mod_cast hd
  norm_num; linarith only [hdR]
private lemma sp_B_5_phi_8 : ∀ d ≤ 68, |(laneInt 80 sp_B_5_phip_8 sp_B_5_phim_8 d : ℝ) / 2 ^ 64 - gtc SG5.aR (1 / (2 * 64)) 8 ((d : ℝ) / 64)| ≤ ((366615177 : ℝ) / 10000000000000000000000000000) := fun d hd => by
  have hp0 := sp_B_5_pbd_6; have hp1 := sp_B_5_pbd_7; simp only [Bool.and_eq_true] at hp0 hp1
  have hes := checkEserStream_of_forall 80 64 8 92233720368547758080 0 113187804032455044 0 56593902016227522 69 0 sp_B_5_phip_6 sp_B_5_phim_6 sp_B_5_phip_7 sp_B_5_phim_7 sp_B_5_phip_8 sp_B_5_phim_8 (fun k hk => by simpa using checkEserChk_sound 256 80 64 8 92233720368547758080 0 113187804032455044 0 56593902016227522 1 0 69 0 _ _ _ _ _ _ sp_B_5_eser_8 k (by omega) (by omega))
  have hm := eser_step_sound (p := 6) hes sp_B_5_al sp_B_5_tb (base := fun k => Real.exp (-π * SG5.aR * ((k : ℝ) / 64) ^ 2)) (δ0 := ((203261873 : ℝ) / 1000000000000000000000000000)) (δ1 := ((518115543 : ℝ) / 10000000000000000000000000000)) (M0 := (2 : ℝ) ^ 34 / 2 ^ 64 + ((203261873 : ℝ) / 1000000000000000000000000000)) (M1 := (2 : ℝ) ^ 28 / 2 ^ 64 + ((518115543 : ℝ) / 10000000000000000000000000000)) (fun k hk => by rw [gtc_eq_base]; exact sp_B_5_phi_6 k (by omega)) (fun k hk => by rw [gtc_eq_base]; exact sp_B_5_phi_7 k (by omega)) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp0.1.1.1 hp0.1.1.2 (by rw [gtc_eq_base]; exact sp_B_5_phi_6 k (by omega))) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp1.1.1.1 hp1.1.1.2 (by rw [gtc_eq_base]; exact sp_B_5_phi_7 k (by omega))) (by positivity) (by positivity) (by positivity) (by positivity) d (by omega)
  rw [← gtc_eq_base SG5.aR 64 8 d]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)]
  have hdR : (d : ℝ) ≤ 68 := by exact_mod_cast hd
  norm_num; linarith only [hdR]
private lemma sp_B_5_phi_9 : ∀ d ≤ 68, |(laneInt 80 sp_B_5_phip_9 sp_B_5_phim_9 d : ℝ) / 2 ^ 64 - gtc SG5.aR (1 / (2 * 64)) 9 ((d : ℝ) / 64)| ≤ ((75714747 : ℝ) / 2000000000000000000000000000) := fun d hd => by
  have hp0 := sp_B_5_pbd_7; have hp1 := sp_B_5_pbd_8; simp only [Bool.and_eq_true] at hp0 hp1
  have hes := checkEserStream_of_forall 80 64 9 110680464442257309696 0 113187804032455044 0 56593902016227522 69 0 sp_B_5_phip_7 sp_B_5_phim_7 sp_B_5_phip_8 sp_B_5_phim_8 sp_B_5_phip_9 sp_B_5_phim_9 (fun k hk => by simpa using checkEserChk_sound 256 80 64 9 110680464442257309696 0 113187804032455044 0 56593902016227522 1 0 69 0 _ _ _ _ _ _ sp_B_5_eser_9 k (by omega) (by omega))
  have hm := eser_step_sound (p := 7) hes sp_B_5_al sp_B_5_tb (base := fun k => Real.exp (-π * SG5.aR * ((k : ℝ) / 64) ^ 2)) (δ0 := ((518115543 : ℝ) / 10000000000000000000000000000)) (δ1 := ((366615177 : ℝ) / 10000000000000000000000000000)) (M0 := (2 : ℝ) ^ 28 / 2 ^ 64 + ((518115543 : ℝ) / 10000000000000000000000000000)) (M1 := (2 : ℝ) ^ 23 / 2 ^ 64 + ((366615177 : ℝ) / 10000000000000000000000000000)) (fun k hk => by rw [gtc_eq_base]; exact sp_B_5_phi_7 k (by omega)) (fun k hk => by rw [gtc_eq_base]; exact sp_B_5_phi_8 k (by omega)) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp0.1.1.1 hp0.1.1.2 (by rw [gtc_eq_base]; exact sp_B_5_phi_7 k (by omega))) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp1.1.1.1 hp1.1.1.2 (by rw [gtc_eq_base]; exact sp_B_5_phi_8 k (by omega))) (by positivity) (by positivity) (by positivity) (by positivity) d (by omega)
  rw [← gtc_eq_base SG5.aR 64 9 d]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)]
  have hdR : (d : ℝ) ≤ 68 := by exact_mod_cast hd
  norm_num; linarith only [hdR]
private lemma sp_B_5_phi_10 : ∀ d ≤ 68, |(laneInt 80 sp_B_5_phip_10 sp_B_5_phim_10 d : ℝ) / 2 ^ 64 - gtc SG5.aR (1 / (2 * 64)) 10 ((d : ℝ) / 64)| ≤ ((85292211 : ℝ) / 2500000000000000000000000000) := fun d hd => by
  have hp0 := sp_B_5_pbd_8; have hp1 := sp_B_5_pbd_9; simp only [Bool.and_eq_true] at hp0 hp1
  have hes := checkEserStream_of_forall 80 64 10 110680464442257309696 0 113187804032455044 0 56593902016227522 69 0 sp_B_5_phip_8 sp_B_5_phim_8 sp_B_5_phip_9 sp_B_5_phim_9 sp_B_5_phip_10 sp_B_5_phim_10 (fun k hk => by simpa using checkEserChk_sound 256 80 64 10 110680464442257309696 0 113187804032455044 0 56593902016227522 1 0 69 0 _ _ _ _ _ _ sp_B_5_eser_10 k (by omega) (by omega))
  have hm := eser_step_sound (p := 8) hes sp_B_5_al sp_B_5_tb (base := fun k => Real.exp (-π * SG5.aR * ((k : ℝ) / 64) ^ 2)) (δ0 := ((366615177 : ℝ) / 10000000000000000000000000000)) (δ1 := ((75714747 : ℝ) / 2000000000000000000000000000)) (M0 := (2 : ℝ) ^ 23 / 2 ^ 64 + ((366615177 : ℝ) / 10000000000000000000000000000)) (M1 := (2 : ℝ) ^ 17 / 2 ^ 64 + ((75714747 : ℝ) / 2000000000000000000000000000)) (fun k hk => by rw [gtc_eq_base]; exact sp_B_5_phi_8 k (by omega)) (fun k hk => by rw [gtc_eq_base]; exact sp_B_5_phi_9 k (by omega)) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp0.1.1.1 hp0.1.1.2 (by rw [gtc_eq_base]; exact sp_B_5_phi_8 k (by omega))) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp1.1.1.1 hp1.1.1.2 (by rw [gtc_eq_base]; exact sp_B_5_phi_9 k (by omega))) (by positivity) (by positivity) (by positivity) (by positivity) d (by omega)
  rw [← gtc_eq_base SG5.aR 64 10 d]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)]
  have hdR : (d : ℝ) ≤ 68 := by exact_mod_cast hd
  norm_num; linarith only [hdR]
private lemma sp_B_5_phi_11 : ∀ d ≤ 68, |(laneInt 80 sp_B_5_phip_11 sp_B_5_phim_11 d : ℝ) / 2 ^ 64 - gtc SG5.aR (1 / (2 * 64)) 11 ((d : ℝ) / 64)| ≤ ((11188123 : ℝ) / 312500000000000000000000000) := fun d hd => by
  have hp0 := sp_B_5_pbd_9; have hp1 := sp_B_5_pbd_10; simp only [Bool.and_eq_true] at hp0 hp1
  have hes := checkEserStream_of_forall 80 64 11 129127208515966861312 0 113187804032455044 0 56593902016227522 69 0 sp_B_5_phip_9 sp_B_5_phim_9 sp_B_5_phip_10 sp_B_5_phim_10 sp_B_5_phip_11 sp_B_5_phim_11 (fun k hk => by simpa using checkEserChk_sound 256 80 64 11 129127208515966861312 0 113187804032455044 0 56593902016227522 1 0 69 0 _ _ _ _ _ _ sp_B_5_eser_11 k (by omega) (by omega))
  have hm := eser_step_sound (p := 9) hes sp_B_5_al sp_B_5_tb (base := fun k => Real.exp (-π * SG5.aR * ((k : ℝ) / 64) ^ 2)) (δ0 := ((75714747 : ℝ) / 2000000000000000000000000000)) (δ1 := ((85292211 : ℝ) / 2500000000000000000000000000)) (M0 := (2 : ℝ) ^ 17 / 2 ^ 64 + ((75714747 : ℝ) / 2000000000000000000000000000)) (M1 := (2 : ℝ) ^ 11 / 2 ^ 64 + ((85292211 : ℝ) / 2500000000000000000000000000)) (fun k hk => by rw [gtc_eq_base]; exact sp_B_5_phi_9 k (by omega)) (fun k hk => by rw [gtc_eq_base]; exact sp_B_5_phi_10 k (by omega)) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp0.1.1.1 hp0.1.1.2 (by rw [gtc_eq_base]; exact sp_B_5_phi_9 k (by omega))) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp1.1.1.1 hp1.1.1.2 (by rw [gtc_eq_base]; exact sp_B_5_phi_10 k (by omega))) (by positivity) (by positivity) (by positivity) (by positivity) d (by omega)
  rw [← gtc_eq_base SG5.aR 64 11 d]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)]
  have hdR : (d : ℝ) ≤ 68 := by exact_mod_cast hd
  norm_num; linarith only [hdR]
private lemma sp_B_5_Bp_0_sound {j : ℕ} (hj1 : 1024 ≤ j) (hj2 : j < 4096) :
    |(laneInt 80 sp_B_5_Bp_0 sp_B_5_Bm_0 (j - 1024) : ℝ) / 2 ^ 64 - ∑ k ∈ range SG5.len, SG5.cR k * ((if ((((j : ℕ) : ℤ) - ((k * 16 : ℕ) : ℤ)).natAbs) ≤ 68 then gtc SG5.aR (1 / (2 * 64)) 0 (((((j : ℕ) : ℤ) - ((k * 16 : ℕ) : ℤ) : ℤ) : ℝ) / 64) else 0) + (if j + k * 16 ≤ 68 then gtc SG5.aR (1 / (2 * 64)) 0 (((j + k * 16 : ℕ) : ℝ) / 64) else 0))| ≤ ((262626107 : ℝ) / 50000000000000000000) := by
  have hpbd := sp_B_5_pbd_0; simp only [Bool.and_eq_true] at hpbd
  have hjt : 1024 + (j - 1024) = j := by omega
  have hc := spatial_conv_nomir_sound (G := SG5) (Q := 64) (stride := 16) (kStart := 60) (nSub := 201) (D := 68) (j0 := 1024) (lenOut := 3072) (B := 65) (tol := 36893488147419103232) (cs := 256) (chunks := 12) (p := 0) (by omega) (by omega) (by norm_num) (by dsimp [SG5]; omega) (by norm_num) (by norm_num) (by omega) (by norm_num) (fun k _ => by have := cb_lane (by omega) (by norm_num) g5_cp_bd (60 + k); rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun k _ => by have := cb_lane (by omega) (by norm_num) g5_cm_bd (60 + k); rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.1 d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.2 d) (Nat.pow_le_pow_right (by omega) (by omega))) SG5_l1 (by positivity) sp_B_5_phi_0 (fun k hk => by omega) (fun k hk hkl => by dsimp [SG5] at hkl; omega) sp_B_5_conv_0 (j - 1024) (by omega)
  rw [hjt] at hc; exact hc.trans (by push_cast; norm_num)
private lemma sp_B_5_Bp_1_sound {j : ℕ} (hj1 : 1024 ≤ j) (hj2 : j < 4096) :
    |(laneInt 80 sp_B_5_Bp_1 sp_B_5_Bm_1 (j - 1024) : ℝ) / 2 ^ 64 - ∑ k ∈ range SG5.len, SG5.cR k * ((if ((((j : ℕ) : ℤ) - ((k * 16 : ℕ) : ℤ)).natAbs) ≤ 68 then gtc SG5.aR (1 / (2 * 64)) 1 (((((j : ℕ) : ℤ) - ((k * 16 : ℕ) : ℤ) : ℤ) : ℝ) / 64) else 0) + (if j + k * 16 ≤ 68 then gtc SG5.aR (1 / (2 * 64)) 1 (((j + k * 16 : ℕ) : ℝ) / 64) else 0))| ≤ ((222769263 : ℝ) / 100000000000000000000) := by
  have hpbd := sp_B_5_pbd_1; simp only [Bool.and_eq_true] at hpbd
  have hjt : 1024 + (j - 1024) = j := by omega
  have hc := spatial_conv_nomir_sound (G := SG5) (Q := 64) (stride := 16) (kStart := 60) (nSub := 201) (D := 68) (j0 := 1024) (lenOut := 3072) (B := 64) (tol := 36893488147419103232) (cs := 256) (chunks := 12) (p := 1) (by omega) (by omega) (by norm_num) (by dsimp [SG5]; omega) (by norm_num) (by norm_num) (by omega) (by norm_num) (fun k _ => by have := cb_lane (by omega) (by norm_num) g5_cp_bd (60 + k); rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun k _ => by have := cb_lane (by omega) (by norm_num) g5_cm_bd (60 + k); rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.1 d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.2 d) (Nat.pow_le_pow_right (by omega) (by omega))) SG5_l1 (by positivity) sp_B_5_phi_1 (fun k hk => by omega) (fun k hk hkl => by dsimp [SG5] at hkl; omega) sp_B_5_conv_1 (j - 1024) (by omega)
  rw [hjt] at hc; exact hc.trans (by push_cast; norm_num)
private lemma sp_B_5_Bp_2_sound {j : ℕ} (hj1 : 1024 ≤ j) (hj2 : j < 4096) :
    |(laneInt 80 sp_B_5_Bp_2 sp_B_5_Bm_2 (j - 1024) : ℝ) / 2 ^ 64 - ∑ k ∈ range SG5.len, SG5.cR k * ((if ((((j : ℕ) : ℤ) - ((k * 16 : ℕ) : ℤ)).natAbs) ≤ 68 then gtc SG5.aR (1 / (2 * 64)) 2 (((((j : ℕ) : ℤ) - ((k * 16 : ℕ) : ℤ) : ℤ) : ℝ) / 64) else 0) + (if j + k * 16 ≤ 68 then gtc SG5.aR (1 / (2 * 64)) 2 (((j + k * 16 : ℕ) : ℝ) / 64) else 0))| ≤ ((473647363 : ℝ) / 1000000000000000000000) := by
  have hpbd := sp_B_5_pbd_2; simp only [Bool.and_eq_true] at hpbd
  have hjt : 1024 + (j - 1024) = j := by omega
  have hc := spatial_conv_nomir_sound (G := SG5) (Q := 64) (stride := 16) (kStart := 60) (nSub := 201) (D := 68) (j0 := 1024) (lenOut := 3072) (B := 64) (tol := 36893488147419103232) (cs := 256) (chunks := 12) (p := 2) (by omega) (by omega) (by norm_num) (by dsimp [SG5]; omega) (by norm_num) (by norm_num) (by omega) (by norm_num) (fun k _ => by have := cb_lane (by omega) (by norm_num) g5_cp_bd (60 + k); rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun k _ => by have := cb_lane (by omega) (by norm_num) g5_cm_bd (60 + k); rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.1 d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.2 d) (Nat.pow_le_pow_right (by omega) (by omega))) SG5_l1 (by positivity) sp_B_5_phi_2 (fun k hk => by omega) (fun k hk hkl => by dsimp [SG5] at hkl; omega) sp_B_5_conv_2 (j - 1024) (by omega)
  rw [hjt] at hc; exact hc.trans (by push_cast; norm_num)
private lemma sp_B_5_Bp_3_sound {j : ℕ} (hj1 : 1024 ≤ j) (hj2 : j < 4096) :
    |(laneInt 80 sp_B_5_Bp_3 sp_B_5_Bm_3 (j - 1024) : ℝ) / 2 ^ 64 - ∑ k ∈ range SG5.len, SG5.cR k * ((if ((((j : ℕ) : ℤ) - ((k * 16 : ℕ) : ℤ)).natAbs) ≤ 68 then gtc SG5.aR (1 / (2 * 64)) 3 (((((j : ℕ) : ℤ) - ((k * 16 : ℕ) : ℤ) : ℤ) : ℝ) / 64) else 0) + (if j + k * 16 ≤ 68 then gtc SG5.aR (1 / (2 * 64)) 3 (((j + k * 16 : ℕ) : ℝ) / 64) else 0))| ≤ ((3409371 : ℝ) / 50000000000000000000) := by
  have hpbd := sp_B_5_pbd_3; simp only [Bool.and_eq_true] at hpbd
  have hjt : 1024 + (j - 1024) = j := by omega
  have hc := spatial_conv_nomir_sound (G := SG5) (Q := 64) (stride := 16) (kStart := 60) (nSub := 201) (D := 68) (j0 := 1024) (lenOut := 3072) (B := 64) (tol := 36893488147419103232) (cs := 256) (chunks := 12) (p := 3) (by omega) (by omega) (by norm_num) (by dsimp [SG5]; omega) (by norm_num) (by norm_num) (by omega) (by norm_num) (fun k _ => by have := cb_lane (by omega) (by norm_num) g5_cp_bd (60 + k); rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun k _ => by have := cb_lane (by omega) (by norm_num) g5_cm_bd (60 + k); rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.1 d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.2 d) (Nat.pow_le_pow_right (by omega) (by omega))) SG5_l1 (by positivity) sp_B_5_phi_3 (fun k hk => by omega) (fun k hk hkl => by dsimp [SG5] at hkl; omega) sp_B_5_conv_3 (j - 1024) (by omega)
  rw [hjt] at hc; exact hc.trans (by push_cast; norm_num)
private lemma sp_B_5_Bp_4_sound {j : ℕ} (hj1 : 1024 ≤ j) (hj2 : j < 4096) :
    |(laneInt 80 sp_B_5_Bp_4 sp_B_5_Bm_4 (j - 1024) : ℝ) / 2 ^ 64 - ∑ k ∈ range SG5.len, SG5.cR k * ((if ((((j : ℕ) : ℤ) - ((k * 16 : ℕ) : ℤ)).natAbs) ≤ 68 then gtc SG5.aR (1 / (2 * 64)) 4 (((((j : ℕ) : ℤ) - ((k * 16 : ℕ) : ℤ) : ℤ) : ℝ) / 64) else 0) + (if j + k * 16 ≤ 68 then gtc SG5.aR (1 / (2 * 64)) 4 (((j + k * 16 : ℕ) : ℝ) / 64) else 0))| ≤ ((187222461 : ℝ) / 25000000000000000000000) := by
  have hpbd := sp_B_5_pbd_4; simp only [Bool.and_eq_true] at hpbd
  have hjt : 1024 + (j - 1024) = j := by omega
  have hc := spatial_conv_nomir_sound (G := SG5) (Q := 64) (stride := 16) (kStart := 60) (nSub := 201) (D := 68) (j0 := 1024) (lenOut := 3072) (B := 64) (tol := 36893488147419103232) (cs := 256) (chunks := 12) (p := 4) (by omega) (by omega) (by norm_num) (by dsimp [SG5]; omega) (by norm_num) (by norm_num) (by omega) (by norm_num) (fun k _ => by have := cb_lane (by omega) (by norm_num) g5_cp_bd (60 + k); rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun k _ => by have := cb_lane (by omega) (by norm_num) g5_cm_bd (60 + k); rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.1 d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.2 d) (Nat.pow_le_pow_right (by omega) (by omega))) SG5_l1 (by positivity) sp_B_5_phi_4 (fun k hk => by omega) (fun k hk hkl => by dsimp [SG5] at hkl; omega) sp_B_5_conv_4 (j - 1024) (by omega)
  rw [hjt] at hc; exact hc.trans (by push_cast; norm_num)
private lemma sp_B_5_Bp_5_sound {j : ℕ} (hj1 : 1024 ≤ j) (hj2 : j < 4096) :
    |(laneInt 80 sp_B_5_Bp_5 sp_B_5_Bm_5 (j - 1024) : ℝ) / 2 ^ 64 - ∑ k ∈ range SG5.len, SG5.cR k * ((if ((((j : ℕ) : ℤ) - ((k * 16 : ℕ) : ℤ)).natAbs) ≤ 68 then gtc SG5.aR (1 / (2 * 64)) 5 (((((j : ℕ) : ℤ) - ((k * 16 : ℕ) : ℤ) : ℤ) : ℝ) / 64) else 0) + (if j + k * 16 ≤ 68 then gtc SG5.aR (1 / (2 * 64)) 5 (((j + k * 16 : ℕ) : ℝ) / 64) else 0))| ≤ ((340076039 : ℝ) / 500000000000000000000000) := by
  have hpbd := sp_B_5_pbd_5; simp only [Bool.and_eq_true] at hpbd
  have hjt : 1024 + (j - 1024) = j := by omega
  have hc := spatial_conv_nomir_sound (G := SG5) (Q := 64) (stride := 16) (kStart := 60) (nSub := 201) (D := 68) (j0 := 1024) (lenOut := 3072) (B := 64) (tol := 36893488147419103232) (cs := 256) (chunks := 12) (p := 5) (by omega) (by omega) (by norm_num) (by dsimp [SG5]; omega) (by norm_num) (by norm_num) (by omega) (by norm_num) (fun k _ => by have := cb_lane (by omega) (by norm_num) g5_cp_bd (60 + k); rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun k _ => by have := cb_lane (by omega) (by norm_num) g5_cm_bd (60 + k); rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.1 d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.2 d) (Nat.pow_le_pow_right (by omega) (by omega))) SG5_l1 (by positivity) sp_B_5_phi_5 (fun k hk => by omega) (fun k hk hkl => by dsimp [SG5] at hkl; omega) sp_B_5_conv_5 (j - 1024) (by omega)
  rw [hjt] at hc; exact hc.trans (by push_cast; norm_num)
private lemma sp_B_5_Bp_6_sound {j : ℕ} (hj1 : 1024 ≤ j) (hj2 : j < 4096) :
    |(laneInt 80 sp_B_5_Bp_6 sp_B_5_Bm_6 (j - 1024) : ℝ) / 2 ^ 64 - ∑ k ∈ range SG5.len, SG5.cR k * ((if ((((j : ℕ) : ℤ) - ((k * 16 : ℕ) : ℤ)).natAbs) ≤ 68 then gtc SG5.aR (1 / (2 * 64)) 6 (((((j : ℕ) : ℤ) - ((k * 16 : ℕ) : ℤ) : ℤ) : ℝ) / 64) else 0) + (if j + k * 16 ≤ 68 then gtc SG5.aR (1 / (2 * 64)) 6 (((j + k * 16 : ℕ) : ℝ) / 64) else 0))| ≤ ((622830477 : ℝ) / 10000000000000000000000000) := by
  have hpbd := sp_B_5_pbd_6; simp only [Bool.and_eq_true] at hpbd
  have hjt : 1024 + (j - 1024) = j := by omega
  have hc := spatial_conv_nomir_sound (G := SG5) (Q := 64) (stride := 16) (kStart := 60) (nSub := 201) (D := 68) (j0 := 1024) (lenOut := 3072) (B := 64) (tol := 36893488147419103232) (cs := 256) (chunks := 12) (p := 6) (by omega) (by omega) (by norm_num) (by dsimp [SG5]; omega) (by norm_num) (by norm_num) (by omega) (by norm_num) (fun k _ => by have := cb_lane (by omega) (by norm_num) g5_cp_bd (60 + k); rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun k _ => by have := cb_lane (by omega) (by norm_num) g5_cm_bd (60 + k); rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.1 d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.2 d) (Nat.pow_le_pow_right (by omega) (by omega))) SG5_l1 (by positivity) sp_B_5_phi_6 (fun k hk => by omega) (fun k hk hkl => by dsimp [SG5] at hkl; omega) sp_B_5_conv_6 (j - 1024) (by omega)
  rw [hjt] at hc; exact hc.trans (by push_cast; norm_num)
private lemma sp_B_5_Bp_7_sound {j : ℕ} (hj1 : 1024 ≤ j) (hj2 : j < 4096) :
    |(laneInt 80 sp_B_5_Bp_7 sp_B_5_Bm_7 (j - 1024) : ℝ) / 2 ^ 64 - ∑ k ∈ range SG5.len, SG5.cR k * ((if ((((j : ℕ) : ℤ) - ((k * 16 : ℕ) : ℤ)).natAbs) ≤ 68 then gtc SG5.aR (1 / (2 * 64)) 7 (((((j : ℕ) : ℤ) - ((k * 16 : ℕ) : ℤ) : ℤ) : ℝ) / 64) else 0) + (if j + k * 16 ≤ 68 then gtc SG5.aR (1 / (2 * 64)) 7 (((j + k * 16 : ℕ) : ℝ) / 64) else 0))| ≤ ((159567643 : ℝ) / 10000000000000000000000000) := by
  have hpbd := sp_B_5_pbd_7; simp only [Bool.and_eq_true] at hpbd
  have hjt : 1024 + (j - 1024) = j := by omega
  have hc := spatial_conv_nomir_sound (G := SG5) (Q := 64) (stride := 16) (kStart := 60) (nSub := 201) (D := 68) (j0 := 1024) (lenOut := 3072) (B := 64) (tol := 36893488147419103232) (cs := 256) (chunks := 12) (p := 7) (by omega) (by omega) (by norm_num) (by dsimp [SG5]; omega) (by norm_num) (by norm_num) (by omega) (by norm_num) (fun k _ => by have := cb_lane (by omega) (by norm_num) g5_cp_bd (60 + k); rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun k _ => by have := cb_lane (by omega) (by norm_num) g5_cm_bd (60 + k); rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.1 d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.2 d) (Nat.pow_le_pow_right (by omega) (by omega))) SG5_l1 (by positivity) sp_B_5_phi_7 (fun k hk => by omega) (fun k hk hkl => by dsimp [SG5] at hkl; omega) sp_B_5_conv_7 (j - 1024) (by omega)
  rw [hjt] at hc; exact hc.trans (by push_cast; norm_num)
private lemma sp_B_5_Bp_8_sound {j : ℕ} (hj1 : 1024 ≤ j) (hj2 : j < 4096) :
    |(laneInt 80 sp_B_5_Bp_8 sp_B_5_Bm_8 (j - 1024) : ℝ) / 2 ^ 64 - ∑ k ∈ range SG5.len, SG5.cR k * ((if ((((j : ℕ) : ℤ) - ((k * 16 : ℕ) : ℤ)).natAbs) ≤ 68 then gtc SG5.aR (1 / (2 * 64)) 8 (((((j : ℕ) : ℤ) - ((k * 16 : ℕ) : ℤ) : ℤ) : ℝ) / 64) else 0) + (if j + k * 16 ≤ 68 then gtc SG5.aR (1 / (2 * 64)) 8 (((j + k * 16 : ℕ) : ℝ) / 64) else 0))| ≤ ((2264521 : ℝ) / 200000000000000000000000) := by
  have hpbd := sp_B_5_pbd_8; simp only [Bool.and_eq_true] at hpbd
  have hjt : 1024 + (j - 1024) = j := by omega
  have hc := spatial_conv_nomir_sound (G := SG5) (Q := 64) (stride := 16) (kStart := 60) (nSub := 201) (D := 68) (j0 := 1024) (lenOut := 3072) (B := 64) (tol := 36893488147419103232) (cs := 256) (chunks := 12) (p := 8) (by omega) (by omega) (by norm_num) (by dsimp [SG5]; omega) (by norm_num) (by norm_num) (by omega) (by norm_num) (fun k _ => by have := cb_lane (by omega) (by norm_num) g5_cp_bd (60 + k); rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun k _ => by have := cb_lane (by omega) (by norm_num) g5_cm_bd (60 + k); rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.1 d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.2 d) (Nat.pow_le_pow_right (by omega) (by omega))) SG5_l1 (by positivity) sp_B_5_phi_8 (fun k hk => by omega) (fun k hk hkl => by dsimp [SG5] at hkl; omega) sp_B_5_conv_8 (j - 1024) (by omega)
  rw [hjt] at hc; exact hc.trans (by push_cast; norm_num)
private lemma sp_B_5_Bp_9_sound {j : ℕ} (hj1 : 1024 ≤ j) (hj2 : j < 4096) :
    |(laneInt 80 sp_B_5_Bp_9 sp_B_5_Bm_9 (j - 1024) : ℝ) / 2 ^ 64 - ∑ k ∈ range SG5.len, SG5.cR k * ((if ((((j : ℕ) : ℤ) - ((k * 16 : ℕ) : ℤ)).natAbs) ≤ 68 then gtc SG5.aR (1 / (2 * 64)) 9 (((((j : ℕ) : ℤ) - ((k * 16 : ℕ) : ℤ) : ℤ) : ℝ) / 64) else 0) + (if j + k * 16 ≤ 68 then gtc SG5.aR (1 / (2 * 64)) 9 (((j + k * 16 : ℕ) : ℝ) / 64) else 0))| ≤ ((58441993 : ℝ) / 5000000000000000000000000) := by
  have hpbd := sp_B_5_pbd_9; simp only [Bool.and_eq_true] at hpbd
  have hjt : 1024 + (j - 1024) = j := by omega
  have hc := spatial_conv_nomir_sound (G := SG5) (Q := 64) (stride := 16) (kStart := 60) (nSub := 201) (D := 68) (j0 := 1024) (lenOut := 3072) (B := 64) (tol := 36893488147419103232) (cs := 256) (chunks := 12) (p := 9) (by omega) (by omega) (by norm_num) (by dsimp [SG5]; omega) (by norm_num) (by norm_num) (by omega) (by norm_num) (fun k _ => by have := cb_lane (by omega) (by norm_num) g5_cp_bd (60 + k); rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun k _ => by have := cb_lane (by omega) (by norm_num) g5_cm_bd (60 + k); rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.1 d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.2 d) (Nat.pow_le_pow_right (by omega) (by omega))) SG5_l1 (by positivity) sp_B_5_phi_9 (fun k hk => by omega) (fun k hk hkl => by dsimp [SG5] at hkl; omega) sp_B_5_conv_9 (j - 1024) (by omega)
  rw [hjt] at hc; exact hc.trans (by push_cast; norm_num)
private lemma sp_B_5_Bp_10_sound {j : ℕ} (hj1 : 1024 ≤ j) (hj2 : j < 4096) :
    |(laneInt 80 sp_B_5_Bp_10 sp_B_5_Bm_10 (j - 1024) : ℝ) / 2 ^ 64 - ∑ k ∈ range SG5.len, SG5.cR k * ((if ((((j : ℕ) : ℤ) - ((k * 16 : ℕ) : ℤ)).natAbs) ≤ 68 then gtc SG5.aR (1 / (2 * 64)) 10 (((((j : ℕ) : ℤ) - ((k * 16 : ℕ) : ℤ) : ℤ) : ℝ) / 64) else 0) + (if j + k * 16 ≤ 68 then gtc SG5.aR (1 / (2 * 64)) 10 (((j + k * 16 : ℕ) : ℝ) / 64) else 0))| ≤ ((21088483 : ℝ) / 2000000000000000000000000) := by
  have hpbd := sp_B_5_pbd_10; simp only [Bool.and_eq_true] at hpbd
  have hjt : 1024 + (j - 1024) = j := by omega
  have hc := spatial_conv_nomir_sound (G := SG5) (Q := 64) (stride := 16) (kStart := 60) (nSub := 201) (D := 68) (j0 := 1024) (lenOut := 3072) (B := 64) (tol := 36893488147419103232) (cs := 256) (chunks := 12) (p := 10) (by omega) (by omega) (by norm_num) (by dsimp [SG5]; omega) (by norm_num) (by norm_num) (by omega) (by norm_num) (fun k _ => by have := cb_lane (by omega) (by norm_num) g5_cp_bd (60 + k); rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun k _ => by have := cb_lane (by omega) (by norm_num) g5_cm_bd (60 + k); rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.1 d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.2 d) (Nat.pow_le_pow_right (by omega) (by omega))) SG5_l1 (by positivity) sp_B_5_phi_10 (fun k hk => by omega) (fun k hk hkl => by dsimp [SG5] at hkl; omega) sp_B_5_conv_10 (j - 1024) (by omega)
  rw [hjt] at hc; exact hc.trans (by push_cast; norm_num)
private lemma sp_B_5_Bp_11_sound {j : ℕ} (hj1 : 1024 ≤ j) (hj2 : j < 4096) :
    |(laneInt 80 sp_B_5_Bp_11 sp_B_5_Bm_11 (j - 1024) : ℝ) / 2 ^ 64 - ∑ k ∈ range SG5.len, SG5.cR k * ((if ((((j : ℕ) : ℤ) - ((k * 16 : ℕ) : ℤ)).natAbs) ≤ 68 then gtc SG5.aR (1 / (2 * 64)) 11 (((((j : ℕ) : ℤ) - ((k * 16 : ℕ) : ℤ) : ℤ) : ℝ) / 64) else 0) + (if j + k * 16 ≤ 68 then gtc SG5.aR (1 / (2 * 64)) 11 (((j + k * 16 : ℕ) : ℝ) / 64) else 0))| ≤ ((110596901 : ℝ) / 10000000000000000000000000) := by
  have hpbd := sp_B_5_pbd_11; simp only [Bool.and_eq_true] at hpbd
  have hjt : 1024 + (j - 1024) = j := by omega
  have hc := spatial_conv_nomir_sound (G := SG5) (Q := 64) (stride := 16) (kStart := 60) (nSub := 201) (D := 68) (j0 := 1024) (lenOut := 3072) (B := 64) (tol := 36893488147419103232) (cs := 256) (chunks := 12) (p := 11) (by omega) (by omega) (by norm_num) (by dsimp [SG5]; omega) (by norm_num) (by norm_num) (by omega) (by norm_num) (fun k _ => by have := cb_lane (by omega) (by norm_num) g5_cp_bd (60 + k); rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun k _ => by have := cb_lane (by omega) (by norm_num) g5_cm_bd (60 + k); rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.1 d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.2 d) (Nat.pow_le_pow_right (by omega) (by omega))) SG5_l1 (by positivity) sp_B_5_phi_11 (fun k hk => by omega) (fun k hk hkl => by dsimp [SG5] at hkl; omega) sp_B_5_conv_11 (j - 1024) (by omega)
  rw [hjt] at hc; exact hc.trans (by push_cast; norm_num)
theorem sp_B_5_sound {j : ℕ} (hj1 : 1024 ≤ j) (hj2 : j < 4096) {u : ℝ} (hu : |u| ≤ 1) :
    |SG5.spatial ((j : ℝ) / 64 + u / (2 * 64)) -
      ∑ p ∈ range (11 + 1), (laneInt 80 (sp_B_5_BpFn p) (sp_B_5_BmFn p) (j - 1024) : ℝ) / 2 ^ 64 * u ^ p| ≤ ((399462619 : ℝ) / 1000000000000000000) := by
  have hBp_all : ∀ p ≤ 11, |(laneInt 80 (sp_B_5_BpFn p) (sp_B_5_BmFn p) (j - 1024) : ℝ) / 2 ^ 64 - ∑ k ∈ range SG5.len, SG5.cR k * ((if ((((j : ℕ) : ℤ) - ((k * 16 : ℕ) : ℤ)).natAbs) ≤ 68 then gtc SG5.aR (1 / (2 * 64)) p (((((j : ℕ) : ℤ) - ((k * 16 : ℕ) : ℤ) : ℤ) : ℝ) / 64) else 0) + (if j + k * 16 ≤ 68 then gtc SG5.aR (1 / (2 * 64)) p (((j + k * 16 : ℕ) : ℝ) / 64) else 0))| ≤ (fun p => match p with | 0 => (((262626107 : ℝ) / 50000000000000000000)) | 1 => (((222769263 : ℝ) / 100000000000000000000)) | 2 => (((473647363 : ℝ) / 1000000000000000000000)) | 3 => (((3409371 : ℝ) / 50000000000000000000)) | 4 => (((187222461 : ℝ) / 25000000000000000000000)) | 5 => (((340076039 : ℝ) / 500000000000000000000000)) | 6 => (((622830477 : ℝ) / 10000000000000000000000000)) | 7 => (((159567643 : ℝ) / 10000000000000000000000000)) | 8 => (((2264521 : ℝ) / 200000000000000000000000)) | 9 => (((58441993 : ℝ) / 5000000000000000000000000)) | 10 => (((21088483 : ℝ) / 2000000000000000000000000)) | 11 => (((110596901 : ℝ) / 10000000000000000000000000)) | _ => 0) p := by
    intro p hp; match p with
    | 0 => exact sp_B_5_Bp_0_sound hj1 hj2
    | 1 => exact sp_B_5_Bp_1_sound hj1 hj2
    | 2 => exact sp_B_5_Bp_2_sound hj1 hj2
    | 3 => exact sp_B_5_Bp_3_sound hj1 hj2
    | 4 => exact sp_B_5_Bp_4_sound hj1 hj2
    | 5 => exact sp_B_5_Bp_5_sound hj1 hj2
    | 6 => exact sp_B_5_Bp_6_sound hj1 hj2
    | 7 => exact sp_B_5_Bp_7_sound hj1 hj2
    | 8 => exact sp_B_5_Bp_8_sound hj1 hj2
    | 9 => exact sp_B_5_Bp_9_sound hj1 hj2
    | 10 => exact sp_B_5_Bp_10_sound hj1 hj2
    | 11 => exact sp_B_5_Bp_11_sound hj1 hj2
    | _ + 12 => omega
  have hpi := pi_bounds
  have hgt := group_spatial_taylor (G := SG5) (Q := 64) (stride := 16) (D := 68) (m := 11) (η := 1 / (2 * 64)) (A := ((210177 : ℝ) / 500000)) (B := ((30683 : ℝ) / 20000000)) rfl (by omega) (by omega) (by norm_num [SG5]) (by positivity) (by norm_num) (by simp only [SG5, SGroup.aR]; push_cast; linarith only [hpi.2]) (by simp only [SG5, SGroup.aR]; push_cast; linarith only [hpi.2]) SG5_l1 hBp_all hu
  have hec : ecoef ((210177 : ℝ) / 500000) ((30683 : ℝ) / 20000000) (11 + 1) ≤ ((16973003 : ℝ) / 100000000000000000000) := by
    simpa using ecoef_le_of_rat ((210177 : ℚ) / 500000) ((30683 : ℚ) / 20000000) ((16973003 : ℚ) / 100000000000000000000) (11 + 1) (by decide +kernel)
  have ht := exp_pi_le (by omega : 0 < 2048) (by positivity : 0 < 1000000000000000000) c_sp_B_5_tail
  have ht' : Real.exp (-π * SG5.aR * ((68 + 1 : ℝ) / 64 - 1 / (2 * 64)) ^ 2) ≤ ((470107 : ℝ) / 1000000000000000000) := by
    push_cast at ht
    rw [show -π * SG5.aR * ((68 + 1 : ℝ) / 64 - 1 / (2 * 64)) ^ 2 = π * ((((-18769) : ℝ) / 2048)) by simp [SG5, SGroup.aR]; ring]
    exact ht
  rw [show u / (2 * (64 : ℝ)) = 1 / (2 * 64) * u by ring]
  refine hgt.trans ?_
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  push_cast; linarith only [hec, ht']

end SignUnc.Swar
