module

public import SignUnc.SwarUpperBase
public import SUCert.SwarSp_A_10
import SignUnc.SwarUpperSp_A_11

@[expose] public section

namespace SignUnc.Swar

open Finset BigOperators Real SignUnc SignUnc.Chk Ival.Ball

private lemma gtc_eq_base (a QR : ℝ) (p d : ℕ) :
    Real.exp (-π * a * ((d : ℝ) / QR) ^ 2) *
      ecoef (((0 + (d : ℤ) : ℤ) : ℝ) * (-2 * π * a * (1 / (2 * QR)) / QR)) (-π * a * (1 / (2 * QR)) ^ 2) p =
    gtc a (1 / (2 * QR)) p ((d : ℝ) / QR) := by
  unfold gtc; refine congrArg _ (congrArg (fun x => ecoef x _ _) ?_); push_cast; ring

noncomputable def sp_A_10_BpFn : ℕ → ℕ | 0 => sp_A_10_Bp_0 | 1 => sp_A_10_Bp_1 | 2 => sp_A_10_Bp_2 | 3 => sp_A_10_Bp_3 | 4 => sp_A_10_Bp_4 | 5 => sp_A_10_Bp_5 | 6 => sp_A_10_Bp_6 | 7 => sp_A_10_Bp_7 | 8 => sp_A_10_Bp_8 | 9 => sp_A_10_Bp_9 | _ => 0
noncomputable def sp_A_10_BmFn : ℕ → ℕ | 0 => sp_A_10_Bm_0 | 1 => sp_A_10_Bm_1 | 2 => sp_A_10_Bm_2 | 3 => sp_A_10_Bm_3 | 4 => sp_A_10_Bm_4 | 5 => sp_A_10_Bm_5 | 6 => sp_A_10_Bm_6 | 7 => sp_A_10_Bm_7 | 8 => sp_A_10_Bm_8 | 9 => sp_A_10_Bm_9 | _ => 0
lemma sp_A_10_B_bd (p t : ℕ) : lane 80 (sp_A_10_BpFn p) t < 2 ^ 74 ∧ lane 80 (sp_A_10_BmFn p) t < 2 ^ 74 := by
  match p with
  | 0 => have h := sp_A_10_pbd_0; simp only [Bool.and_eq_true] at h; exact ⟨lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.1.2 t) (Nat.pow_le_pow_right (by omega) (by omega)), lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.2 t) (Nat.pow_le_pow_right (by omega) (by omega))⟩
  | 1 => have h := sp_A_10_pbd_1; simp only [Bool.and_eq_true] at h; exact ⟨lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.1.2 t) (Nat.pow_le_pow_right (by omega) (by omega)), lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.2 t) (Nat.pow_le_pow_right (by omega) (by omega))⟩
  | 2 => have h := sp_A_10_pbd_2; simp only [Bool.and_eq_true] at h; exact ⟨lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.1.2 t) (Nat.pow_le_pow_right (by omega) (by omega)), lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.2 t) (Nat.pow_le_pow_right (by omega) (by omega))⟩
  | 3 => have h := sp_A_10_pbd_3; simp only [Bool.and_eq_true] at h; exact ⟨lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.1.2 t) (Nat.pow_le_pow_right (by omega) (by omega)), lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.2 t) (Nat.pow_le_pow_right (by omega) (by omega))⟩
  | 4 => have h := sp_A_10_pbd_4; simp only [Bool.and_eq_true] at h; exact ⟨lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.1.2 t) (Nat.pow_le_pow_right (by omega) (by omega)), lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.2 t) (Nat.pow_le_pow_right (by omega) (by omega))⟩
  | 5 => have h := sp_A_10_pbd_5; simp only [Bool.and_eq_true] at h; exact ⟨lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.1.2 t) (Nat.pow_le_pow_right (by omega) (by omega)), lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.2 t) (Nat.pow_le_pow_right (by omega) (by omega))⟩
  | 6 => have h := sp_A_10_pbd_6; simp only [Bool.and_eq_true] at h; exact ⟨lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.1.2 t) (Nat.pow_le_pow_right (by omega) (by omega)), lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.2 t) (Nat.pow_le_pow_right (by omega) (by omega))⟩
  | 7 => have h := sp_A_10_pbd_7; simp only [Bool.and_eq_true] at h; exact ⟨lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.1.2 t) (Nat.pow_le_pow_right (by omega) (by omega)), lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.2 t) (Nat.pow_le_pow_right (by omega) (by omega))⟩
  | 8 => have h := sp_A_10_pbd_8; simp only [Bool.and_eq_true] at h; exact ⟨lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.1.2 t) (Nat.pow_le_pow_right (by omega) (by omega)), lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.2 t) (Nat.pow_le_pow_right (by omega) (by omega))⟩
  | 9 => have h := sp_A_10_pbd_9; simp only [Bool.and_eq_true] at h; exact ⟨lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.1.2 t) (Nat.pow_le_pow_right (by omega) (by omega)), lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.2 t) (Nat.pow_le_pow_right (by omega) (by omega))⟩
  | _ + 10 => simp [sp_A_10_BpFn, sp_A_10_BmFn, lane_zero]
lemma sp_A_10_phi0_sound : ∀ d ≤ 92, |(lane 80 sp_A_10_phip_0 d : ℝ) / 2 ^ 64 - Real.exp (-π * SG10.aR * ((d : ℝ) / 512) ^ 2)| ≤ ((313711731 : ℝ) / 10000000000000000000000) := by
  have hrec := sp_A_10_rec; simp only [Bool.and_eq_true, beq_iff_eq] at hrec
  have hd0 := exp_pi_near (by omega : 0 < 1024) c_sp_A_10_d0
  have hw := exp_pi_near (by omega : 0 < 512) c_sp_A_10_w
  have hdw := checkScaleConstW_of_forall 80 80 18333902816353844326 0 64 36893488147419103232 92 _ 0 _ 0 (fun j hj => by simpa using checkScaleConstChk_sound 256 80 80 18333902816353844326 0 64 36893488147419103232 1 0 92 _ 0 _ 0 hrec.1.2 j (by omega) (by omega))
  have hew := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 92 _ 0 _ 0 _ 0 (fun j hj => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 1 0 92 _ 0 _ 0 _ 0 hrec.2 j (by omega) (by omega))
  have her := exp_rec_cert_sound (W := 80) (P := 64) (N := 92) (tol := 36893488147419103232) (c := SG10.aR) (y0 := 0) (Δ := 1 / 512) (e0 := 16 / 2 ^ 64) (ew := 16 / 2 ^ 64) (by norm_num [SG10, SGroup.aR]) (by norm_num) (by norm_num) (by positivity) (by positivity) (by rw [hrec.1.1.1]; norm_num) (by rw [hrec.1.1.2]; convert hd0 using 3; simp [SG10, SGroup.aR]; ring) (by convert hw using 3; simp [SG10, SGroup.aR]; ring) hdw hew (by norm_num) (by norm_num)
  intro d hd; have h := her d hd; rw [zero_add, show (d : ℝ) * (1 / 512) = (d : ℝ) / 512 by ring] at h
  exact h.trans (by (have hdR : (d : ℝ) ≤ 92 := by exact_mod_cast hd); push_cast; linarith only [hdR])
private lemma sp_A_10_al : |(((0 : ℤ) - 56593902016227522 : ℤ) : ℝ) / 2 ^ 64 - (-2 * π * SG10.aR * (1 / (2 * 512)) / 512)| ≤ 16 / 2 ^ 64 := by
  have h := pi_mul_near (by omega : 0 < 1024) c_sp_A_10_al; convert h using 2; simp [SG10, SGroup.aR]; ring
private lemma sp_A_10_tb : |(((0 : ℤ) - 28296951008113761 : ℤ) : ℝ) / 2 ^ 64 - 2 * (-π * SG10.aR * (1 / (2 * 512)) ^ 2)| ≤ 16 / 2 ^ 64 := by
  have h := pi_mul_near (by omega : 0 < 2048) c_sp_A_10_tb; convert h using 2; simp [SG10, SGroup.aR]; ring
private lemma sp_A_10_phi_0 : ∀ d ≤ 92, |(laneInt 80 sp_A_10_phip_0 sp_A_10_phim_0 d : ℝ) / 2 ^ 64 - gtc SG10.aR (1 / (2 * 512)) 0 ((d : ℝ) / 512)| ≤ ((313711731 : ℝ) / 10000000000000000000000) := fun d hd => by
  simpa [gtc, sp_A_10_phim_0, laneInt, lane_zero] using sp_A_10_phi0_sound d hd
private lemma sp_A_10_phi_1 : ∀ d ≤ 92, |(laneInt 80 sp_A_10_phip_1 sp_A_10_phim_1 d : ℝ) / 2 ^ 64 - gtc SG10.aR (1 / (2 * 512)) 1 ((d : ℝ) / 512)| ≤ ((56339337 : ℝ) / 6250000000000000000000) := fun d hd => by
  have hpbd0 := sp_A_10_pbd_0; simp only [Bool.and_eq_true] at hpbd0
  have hes1 := checkEserStream_of_forall 80 64 1 36893488147419103232 0 56593902016227522 0 0 93 0 0 0 sp_A_10_phip_0 0 sp_A_10_phip_1 sp_A_10_phim_1 (fun k hk => by simpa using checkEserChk_sound 256 80 64 1 36893488147419103232 0 56593902016227522 0 0 1 0 93 0 0 0 _ _ _ _ sp_A_10_eser_1 k (by omega) (by omega))
  have hm := mul_idx_scale_sound (by omega : 0 < 1) hes1 sp_A_10_al (u := fun k => gtc SG10.aR (1 / (2 * 512)) 0 ((k : ℝ) / 512)) (δu := ((313711731 : ℝ) / 10000000000000000000000)) (Mu := (2 : ℝ) ^ 65 / 2 ^ 64 + ((313711731 : ℝ) / 10000000000000000000000)) (fun k hk => by simpa [sp_A_10_phim_0] using sp_A_10_phi_0 k (by omega)) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hpbd0.1.1.1 hpbd0.1.1.2 (sp_A_10_phi_0 k (by omega))) (by positivity) (by positivity) d (by omega)
  rw [show gtc SG10.aR (1 / (2 * 512)) 1 ((d : ℝ) / 512) = ((0 + (d : ℤ) : ℤ) : ℝ) * (-2 * π * SG10.aR * (1 / (2 * 512)) / 512) * gtc SG10.aR (1 / (2 * 512)) 0 ((d : ℝ) / 512) / (1 : ℕ) by simp [gtc]; ring]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)]
  have hdR : (d : ℝ) ≤ 92 := by exact_mod_cast hd
  norm_num; linarith only [hdR]
private lemma sp_A_10_phi_2 : ∀ d ≤ 92, |(laneInt 80 sp_A_10_phip_2 sp_A_10_phim_2 d : ℝ) / 2 ^ 64 - gtc SG10.aR (1 / (2 * 512)) 2 ((d : ℝ) / 512)| ≤ ((1014383 : ℝ) / 781250000000000000000) := fun d hd => by
  have hp0 := sp_A_10_pbd_0; have hp1 := sp_A_10_pbd_1; simp only [Bool.and_eq_true] at hp0 hp1
  have hes := checkEserStream_of_forall 80 64 2 55340232221128654848 0 56593902016227522 0 28296951008113761 93 0 sp_A_10_phip_0 sp_A_10_phim_0 sp_A_10_phip_1 sp_A_10_phim_1 sp_A_10_phip_2 sp_A_10_phim_2 (fun k hk => by simpa using checkEserChk_sound 256 80 64 2 55340232221128654848 0 56593902016227522 0 28296951008113761 1 0 93 0 _ _ _ _ _ _ sp_A_10_eser_2 k (by omega) (by omega))
  have hm := eser_step_sound (p := 0) hes sp_A_10_al sp_A_10_tb (base := fun k => Real.exp (-π * SG10.aR * ((k : ℝ) / 512) ^ 2)) (δ0 := ((313711731 : ℝ) / 10000000000000000000000)) (δ1 := ((56339337 : ℝ) / 6250000000000000000000)) (M0 := (2 : ℝ) ^ 65 / 2 ^ 64 + ((313711731 : ℝ) / 10000000000000000000000)) (M1 := (2 : ℝ) ^ 59 / 2 ^ 64 + ((56339337 : ℝ) / 6250000000000000000000)) (fun k hk => by rw [gtc_eq_base]; exact sp_A_10_phi_0 k (by omega)) (fun k hk => by rw [gtc_eq_base]; exact sp_A_10_phi_1 k (by omega)) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp0.1.1.1 hp0.1.1.2 (by rw [gtc_eq_base]; exact sp_A_10_phi_0 k (by omega))) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp1.1.1.1 hp1.1.1.2 (by rw [gtc_eq_base]; exact sp_A_10_phi_1 k (by omega))) (by positivity) (by positivity) (by positivity) (by positivity) d (by omega)
  rw [← gtc_eq_base SG10.aR 512 2 d]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)]
  have hdR : (d : ℝ) ≤ 92 := by exact_mod_cast hd
  norm_num; linarith only [hdR]
private lemma sp_A_10_phi_3 : ∀ d ≤ 92, |(laneInt 80 sp_A_10_phip_3 sp_A_10_phim_3 d : ℝ) / 2 ^ 64 - gtc SG10.aR (1 / (2 * 512)) 3 ((d : ℝ) / 512)| ≤ ((126858303 : ℝ) / 1000000000000000000000000) := fun d hd => by
  have hp0 := sp_A_10_pbd_1; have hp1 := sp_A_10_pbd_2; simp only [Bool.and_eq_true] at hp0 hp1
  have hes := checkEserStream_of_forall 80 64 3 55340232221128654848 0 56593902016227522 0 28296951008113761 93 0 sp_A_10_phip_1 sp_A_10_phim_1 sp_A_10_phip_2 sp_A_10_phim_2 sp_A_10_phip_3 sp_A_10_phim_3 (fun k hk => by simpa using checkEserChk_sound 256 80 64 3 55340232221128654848 0 56593902016227522 0 28296951008113761 1 0 93 0 _ _ _ _ _ _ sp_A_10_eser_3 k (by omega) (by omega))
  have hm := eser_step_sound (p := 1) hes sp_A_10_al sp_A_10_tb (base := fun k => Real.exp (-π * SG10.aR * ((k : ℝ) / 512) ^ 2)) (δ0 := ((56339337 : ℝ) / 6250000000000000000000)) (δ1 := ((1014383 : ℝ) / 781250000000000000000)) (M0 := (2 : ℝ) ^ 59 / 2 ^ 64 + ((56339337 : ℝ) / 6250000000000000000000)) (M1 := (2 : ℝ) ^ 54 / 2 ^ 64 + ((1014383 : ℝ) / 781250000000000000000)) (fun k hk => by rw [gtc_eq_base]; exact sp_A_10_phi_1 k (by omega)) (fun k hk => by rw [gtc_eq_base]; exact sp_A_10_phi_2 k (by omega)) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp0.1.1.1 hp0.1.1.2 (by rw [gtc_eq_base]; exact sp_A_10_phi_1 k (by omega))) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp1.1.1.1 hp1.1.1.2 (by rw [gtc_eq_base]; exact sp_A_10_phi_2 k (by omega))) (by positivity) (by positivity) (by positivity) (by positivity) d (by omega)
  rw [← gtc_eq_base SG10.aR 512 3 d]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)]
  have hdR : (d : ℝ) ≤ 92 := by exact_mod_cast hd
  norm_num; linarith only [hdR]
private lemma sp_A_10_phi_4 : ∀ d ≤ 92, |(laneInt 80 sp_A_10_phip_4 sp_A_10_phim_4 d : ℝ) / 2 ^ 64 - gtc SG10.aR (1 / (2 * 512)) 4 ((d : ℝ) / 512)| ≤ ((474531251 : ℝ) / 50000000000000000000000000) := fun d hd => by
  have hp0 := sp_A_10_pbd_2; have hp1 := sp_A_10_pbd_3; simp only [Bool.and_eq_true] at hp0 hp1
  have hes := checkEserStream_of_forall 80 64 4 55340232221128654848 0 56593902016227522 0 28296951008113761 93 0 sp_A_10_phip_2 sp_A_10_phim_2 sp_A_10_phip_3 sp_A_10_phim_3 sp_A_10_phip_4 sp_A_10_phim_4 (fun k hk => by simpa using checkEserChk_sound 256 80 64 4 55340232221128654848 0 56593902016227522 0 28296951008113761 1 0 93 0 _ _ _ _ _ _ sp_A_10_eser_4 k (by omega) (by omega))
  have hm := eser_step_sound (p := 2) hes sp_A_10_al sp_A_10_tb (base := fun k => Real.exp (-π * SG10.aR * ((k : ℝ) / 512) ^ 2)) (δ0 := ((1014383 : ℝ) / 781250000000000000000)) (δ1 := ((126858303 : ℝ) / 1000000000000000000000000)) (M0 := (2 : ℝ) ^ 54 / 2 ^ 64 + ((1014383 : ℝ) / 781250000000000000000)) (M1 := (2 : ℝ) ^ 48 / 2 ^ 64 + ((126858303 : ℝ) / 1000000000000000000000000)) (fun k hk => by rw [gtc_eq_base]; exact sp_A_10_phi_2 k (by omega)) (fun k hk => by rw [gtc_eq_base]; exact sp_A_10_phi_3 k (by omega)) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp0.1.1.1 hp0.1.1.2 (by rw [gtc_eq_base]; exact sp_A_10_phi_2 k (by omega))) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp1.1.1.1 hp1.1.1.2 (by rw [gtc_eq_base]; exact sp_A_10_phi_3 k (by omega))) (by positivity) (by positivity) (by positivity) (by positivity) d (by omega)
  rw [← gtc_eq_base SG10.aR 512 4 d]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)]
  have hdR : (d : ℝ) ≤ 92 := by exact_mod_cast hd
  norm_num; linarith only [hdR]
private lemma sp_A_10_phi_5 : ∀ d ≤ 92, |(laneInt 80 sp_A_10_phip_5 sp_A_10_phim_5 d : ℝ) / 2 ^ 64 - gtc SG10.aR (1 / (2 * 512)) 5 ((d : ℝ) / 512)| ≤ ((309024223 : ℝ) / 500000000000000000000000000) := fun d hd => by
  have hp0 := sp_A_10_pbd_3; have hp1 := sp_A_10_pbd_4; simp only [Bool.and_eq_true] at hp0 hp1
  have hes := checkEserStream_of_forall 80 64 5 73786976294838206464 0 56593902016227522 0 28296951008113761 93 0 sp_A_10_phip_3 sp_A_10_phim_3 sp_A_10_phip_4 sp_A_10_phim_4 sp_A_10_phip_5 sp_A_10_phim_5 (fun k hk => by simpa using checkEserChk_sound 256 80 64 5 73786976294838206464 0 56593902016227522 0 28296951008113761 1 0 93 0 _ _ _ _ _ _ sp_A_10_eser_5 k (by omega) (by omega))
  have hm := eser_step_sound (p := 3) hes sp_A_10_al sp_A_10_tb (base := fun k => Real.exp (-π * SG10.aR * ((k : ℝ) / 512) ^ 2)) (δ0 := ((126858303 : ℝ) / 1000000000000000000000000)) (δ1 := ((474531251 : ℝ) / 50000000000000000000000000)) (M0 := (2 : ℝ) ^ 48 / 2 ^ 64 + ((126858303 : ℝ) / 1000000000000000000000000)) (M1 := (2 : ℝ) ^ 43 / 2 ^ 64 + ((474531251 : ℝ) / 50000000000000000000000000)) (fun k hk => by rw [gtc_eq_base]; exact sp_A_10_phi_3 k (by omega)) (fun k hk => by rw [gtc_eq_base]; exact sp_A_10_phi_4 k (by omega)) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp0.1.1.1 hp0.1.1.2 (by rw [gtc_eq_base]; exact sp_A_10_phi_3 k (by omega))) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp1.1.1.1 hp1.1.1.2 (by rw [gtc_eq_base]; exact sp_A_10_phi_4 k (by omega))) (by positivity) (by positivity) (by positivity) (by positivity) d (by omega)
  rw [← gtc_eq_base SG10.aR 512 5 d]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)]
  have hdR : (d : ℝ) ≤ 92 := by exact_mod_cast hd
  norm_num; linarith only [hdR]
private lemma sp_A_10_phi_6 : ∀ d ≤ 92, |(laneInt 80 sp_A_10_phip_6 sp_A_10_phim_6 d : ℝ) / 2 ^ 64 - gtc SG10.aR (1 / (2 * 512)) 6 ((d : ℝ) / 512)| ≤ ((135281859 : ℝ) / 2000000000000000000000000000) := fun d hd => by
  have hp0 := sp_A_10_pbd_4; have hp1 := sp_A_10_pbd_5; simp only [Bool.and_eq_true] at hp0 hp1
  have hes := checkEserStream_of_forall 80 64 6 73786976294838206464 0 56593902016227522 0 28296951008113761 93 0 sp_A_10_phip_4 sp_A_10_phim_4 sp_A_10_phip_5 sp_A_10_phim_5 sp_A_10_phip_6 sp_A_10_phim_6 (fun k hk => by simpa using checkEserChk_sound 256 80 64 6 73786976294838206464 0 56593902016227522 0 28296951008113761 1 0 93 0 _ _ _ _ _ _ sp_A_10_eser_6 k (by omega) (by omega))
  have hm := eser_step_sound (p := 4) hes sp_A_10_al sp_A_10_tb (base := fun k => Real.exp (-π * SG10.aR * ((k : ℝ) / 512) ^ 2)) (δ0 := ((474531251 : ℝ) / 50000000000000000000000000)) (δ1 := ((309024223 : ℝ) / 500000000000000000000000000)) (M0 := (2 : ℝ) ^ 43 / 2 ^ 64 + ((474531251 : ℝ) / 50000000000000000000000000)) (M1 := (2 : ℝ) ^ 37 / 2 ^ 64 + ((309024223 : ℝ) / 500000000000000000000000000)) (fun k hk => by rw [gtc_eq_base]; exact sp_A_10_phi_4 k (by omega)) (fun k hk => by rw [gtc_eq_base]; exact sp_A_10_phi_5 k (by omega)) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp0.1.1.1 hp0.1.1.2 (by rw [gtc_eq_base]; exact sp_A_10_phi_4 k (by omega))) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp1.1.1.1 hp1.1.1.2 (by rw [gtc_eq_base]; exact sp_A_10_phi_5 k (by omega))) (by positivity) (by positivity) (by positivity) (by positivity) d (by omega)
  rw [← gtc_eq_base SG10.aR 512 6 d]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)]
  have hdR : (d : ℝ) ≤ 92 := by exact_mod_cast hd
  norm_num; linarith only [hdR]
private lemma sp_A_10_phi_7 : ∀ d ≤ 92, |(laneInt 80 sp_A_10_phip_7 sp_A_10_phim_7 d : ℝ) / 2 ^ 64 - gtc SG10.aR (1 / (2 * 512)) 7 ((d : ℝ) / 512)| ≤ ((25990219 : ℝ) / 625000000000000000000000000) := fun d hd => by
  have hp0 := sp_A_10_pbd_5; have hp1 := sp_A_10_pbd_6; simp only [Bool.and_eq_true] at hp0 hp1
  have hes := checkEserStream_of_forall 80 64 7 92233720368547758080 0 56593902016227522 0 28296951008113761 93 0 sp_A_10_phip_5 sp_A_10_phim_5 sp_A_10_phip_6 sp_A_10_phim_6 sp_A_10_phip_7 sp_A_10_phim_7 (fun k hk => by simpa using checkEserChk_sound 256 80 64 7 92233720368547758080 0 56593902016227522 0 28296951008113761 1 0 93 0 _ _ _ _ _ _ sp_A_10_eser_7 k (by omega) (by omega))
  have hm := eser_step_sound (p := 5) hes sp_A_10_al sp_A_10_tb (base := fun k => Real.exp (-π * SG10.aR * ((k : ℝ) / 512) ^ 2)) (δ0 := ((309024223 : ℝ) / 500000000000000000000000000)) (δ1 := ((135281859 : ℝ) / 2000000000000000000000000000)) (M0 := (2 : ℝ) ^ 37 / 2 ^ 64 + ((309024223 : ℝ) / 500000000000000000000000000)) (M1 := (2 : ℝ) ^ 31 / 2 ^ 64 + ((135281859 : ℝ) / 2000000000000000000000000000)) (fun k hk => by rw [gtc_eq_base]; exact sp_A_10_phi_5 k (by omega)) (fun k hk => by rw [gtc_eq_base]; exact sp_A_10_phi_6 k (by omega)) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp0.1.1.1 hp0.1.1.2 (by rw [gtc_eq_base]; exact sp_A_10_phi_5 k (by omega))) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp1.1.1.1 hp1.1.1.2 (by rw [gtc_eq_base]; exact sp_A_10_phi_6 k (by omega))) (by positivity) (by positivity) (by positivity) (by positivity) d (by omega)
  rw [← gtc_eq_base SG10.aR 512 7 d]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)]
  have hdR : (d : ℝ) ≤ 92 := by exact_mod_cast hd
  norm_num; linarith only [hdR]
private lemma sp_A_10_phi_8 : ∀ d ≤ 92, |(laneInt 80 sp_A_10_phip_8 sp_A_10_phim_8 d : ℝ) / 2 ^ 64 - gtc SG10.aR (1 / (2 * 512)) 8 ((d : ℝ) / 512)| ≤ ((176807243 : ℝ) / 5000000000000000000000000000) := fun d hd => by
  have hp0 := sp_A_10_pbd_6; have hp1 := sp_A_10_pbd_7; simp only [Bool.and_eq_true] at hp0 hp1
  have hes := checkEserStream_of_forall 80 64 8 92233720368547758080 0 56593902016227522 0 28296951008113761 93 0 sp_A_10_phip_6 sp_A_10_phim_6 sp_A_10_phip_7 sp_A_10_phim_7 sp_A_10_phip_8 sp_A_10_phim_8 (fun k hk => by simpa using checkEserChk_sound 256 80 64 8 92233720368547758080 0 56593902016227522 0 28296951008113761 1 0 93 0 _ _ _ _ _ _ sp_A_10_eser_8 k (by omega) (by omega))
  have hm := eser_step_sound (p := 6) hes sp_A_10_al sp_A_10_tb (base := fun k => Real.exp (-π * SG10.aR * ((k : ℝ) / 512) ^ 2)) (δ0 := ((135281859 : ℝ) / 2000000000000000000000000000)) (δ1 := ((25990219 : ℝ) / 625000000000000000000000000)) (M0 := (2 : ℝ) ^ 31 / 2 ^ 64 + ((135281859 : ℝ) / 2000000000000000000000000000)) (M1 := (2 : ℝ) ^ 25 / 2 ^ 64 + ((25990219 : ℝ) / 625000000000000000000000000)) (fun k hk => by rw [gtc_eq_base]; exact sp_A_10_phi_6 k (by omega)) (fun k hk => by rw [gtc_eq_base]; exact sp_A_10_phi_7 k (by omega)) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp0.1.1.1 hp0.1.1.2 (by rw [gtc_eq_base]; exact sp_A_10_phi_6 k (by omega))) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp1.1.1.1 hp1.1.1.2 (by rw [gtc_eq_base]; exact sp_A_10_phi_7 k (by omega))) (by positivity) (by positivity) (by positivity) (by positivity) d (by omega)
  rw [← gtc_eq_base SG10.aR 512 8 d]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)]
  have hdR : (d : ℝ) ≤ 92 := by exact_mod_cast hd
  norm_num; linarith only [hdR]
private lemma sp_A_10_phi_9 : ∀ d ≤ 92, |(laneInt 80 sp_A_10_phip_9 sp_A_10_phim_9 d : ℝ) / 2 ^ 64 - gtc SG10.aR (1 / (2 * 512)) 9 ((d : ℝ) / 512)| ≤ ((186280721 : ℝ) / 5000000000000000000000000000) := fun d hd => by
  have hp0 := sp_A_10_pbd_7; have hp1 := sp_A_10_pbd_8; simp only [Bool.and_eq_true] at hp0 hp1
  have hes := checkEserStream_of_forall 80 64 9 110680464442257309696 0 56593902016227522 0 28296951008113761 93 0 sp_A_10_phip_7 sp_A_10_phim_7 sp_A_10_phip_8 sp_A_10_phim_8 sp_A_10_phip_9 sp_A_10_phim_9 (fun k hk => by simpa using checkEserChk_sound 256 80 64 9 110680464442257309696 0 56593902016227522 0 28296951008113761 1 0 93 0 _ _ _ _ _ _ sp_A_10_eser_9 k (by omega) (by omega))
  have hm := eser_step_sound (p := 7) hes sp_A_10_al sp_A_10_tb (base := fun k => Real.exp (-π * SG10.aR * ((k : ℝ) / 512) ^ 2)) (δ0 := ((25990219 : ℝ) / 625000000000000000000000000)) (δ1 := ((176807243 : ℝ) / 5000000000000000000000000000)) (M0 := (2 : ℝ) ^ 25 / 2 ^ 64 + ((25990219 : ℝ) / 625000000000000000000000000)) (M1 := (2 : ℝ) ^ 19 / 2 ^ 64 + ((176807243 : ℝ) / 5000000000000000000000000000)) (fun k hk => by rw [gtc_eq_base]; exact sp_A_10_phi_7 k (by omega)) (fun k hk => by rw [gtc_eq_base]; exact sp_A_10_phi_8 k (by omega)) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp0.1.1.1 hp0.1.1.2 (by rw [gtc_eq_base]; exact sp_A_10_phi_7 k (by omega))) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp1.1.1.1 hp1.1.1.2 (by rw [gtc_eq_base]; exact sp_A_10_phi_8 k (by omega))) (by positivity) (by positivity) (by positivity) (by positivity) d (by omega)
  rw [← gtc_eq_base SG10.aR 512 9 d]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)]
  have hdR : (d : ℝ) ≤ 92 := by exact_mod_cast hd
  norm_num; linarith only [hdR]
private lemma sp_A_10_Bp_0_sound {j : ℕ} (hj1 : 282 ≤ j) (hj2 : j < 1792) :
    |(laneInt 80 sp_A_10_Bp_0 sp_A_10_Bm_0 (j - 282) : ℝ) / 2 ^ 64 - ∑ k ∈ range SG10.len, SG10.cR k * ((if ((((j : ℕ) : ℤ) - ((k * 16 : ℕ) : ℤ)).natAbs) ≤ 92 then gtc SG10.aR (1 / (2 * 512)) 0 (((((j : ℕ) : ℤ) - ((k * 16 : ℕ) : ℤ) : ℤ) : ℝ) / 512) else 0) + (if j + k * 16 ≤ 92 then gtc SG10.aR (1 / (2 * 512)) 0 (((j + k * 16 : ℕ) : ℝ) / 512) else 0))| ≤ ((261222557 : ℝ) / 100000000000000000000) := by
  have hpbd := sp_A_10_pbd_0; simp only [Bool.and_eq_true] at hpbd
  have hjt : 282 + (j - 282) = j := by omega
  have hc := spatial_conv_sym_sound (G := SG10) (Q := 512) (stride := 16) (mOff := 0) (mirCnt := 0) (nSub := 97) (D := 92) (j0 := 282) (lenOut := 1510) (B := 65) (tol := 36893488147419103232) (cs := 256) (chunks := 6) (p := 0) (by omega) (by omega) (by omega) (by norm_num) (by omega) (by dsimp [SG10]; omega) (by norm_num) (by norm_num) (by norm_num) (fun k _ => by have := cb_lane (by omega) (by norm_num) g10_cp_bd k; rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun k _ => by have := cb_lane (by omega) (by norm_num) g10_cm_bd k; rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.1 d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.2 d) (Nat.pow_le_pow_right (by omega) (by omega))) SG10_l1 (by positivity) sp_A_10_phi_0 (fun k hk t ht hle => by dsimp [SG10] at hk; omega) (fun k hk t ht hle => by dsimp [SG10] at hk; omega) sp_A_10_conv_0 (j - 282) (by omega)
  rw [hjt] at hc; exact hc.trans (by push_cast; norm_num)
private lemma sp_A_10_Bp_1_sound {j : ℕ} (hj1 : 282 ≤ j) (hj2 : j < 1792) :
    |(laneInt 80 sp_A_10_Bp_1 sp_A_10_Bm_1 (j - 282) : ℝ) / 2 ^ 64 - ∑ k ∈ range SG10.len, SG10.cR k * ((if ((((j : ℕ) : ℤ) - ((k * 16 : ℕ) : ℤ)).natAbs) ≤ 92 then gtc SG10.aR (1 / (2 * 512)) 1 (((((j : ℕ) : ℤ) - ((k * 16 : ℕ) : ℤ) : ℤ) : ℝ) / 512) else 0) + (if j + k * 16 ≤ 92 then gtc SG10.aR (1 / (2 * 512)) 1 (((j + k * 16 : ℕ) : ℝ) / 512) else 0))| ≤ ((150121077 : ℝ) / 200000000000000000000) := by
  have hpbd := sp_A_10_pbd_1; simp only [Bool.and_eq_true] at hpbd
  have hjt : 282 + (j - 282) = j := by omega
  have hc := spatial_conv_sym_sound (G := SG10) (Q := 512) (stride := 16) (mOff := 0) (mirCnt := 0) (nSub := 97) (D := 92) (j0 := 282) (lenOut := 1510) (B := 65) (tol := 36893488147419103232) (cs := 256) (chunks := 6) (p := 1) (by omega) (by omega) (by omega) (by norm_num) (by omega) (by dsimp [SG10]; omega) (by norm_num) (by norm_num) (by norm_num) (fun k _ => by have := cb_lane (by omega) (by norm_num) g10_cp_bd k; rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun k _ => by have := cb_lane (by omega) (by norm_num) g10_cm_bd k; rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.1 d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.2 d) (Nat.pow_le_pow_right (by omega) (by omega))) SG10_l1 (by positivity) sp_A_10_phi_1 (fun k hk t ht hle => by dsimp [SG10] at hk; omega) (fun k hk t ht hle => by dsimp [SG10] at hk; omega) sp_A_10_conv_1 (j - 282) (by omega)
  rw [hjt] at hc; exact hc.trans (by push_cast; norm_num)
private lemma sp_A_10_Bp_2_sound {j : ℕ} (hj1 : 282 ≤ j) (hj2 : j < 1792) :
    |(laneInt 80 sp_A_10_Bp_2 sp_A_10_Bm_2 (j - 282) : ℝ) / 2 ^ 64 - ∑ k ∈ range SG10.len, SG10.cR k * ((if ((((j : ℕ) : ℤ) - ((k * 16 : ℕ) : ℤ)).natAbs) ≤ 92 then gtc SG10.aR (1 / (2 * 512)) 2 (((((j : ℕ) : ℤ) - ((k * 16 : ℕ) : ℤ) : ℤ) : ℝ) / 512) else 0) + (if j + k * 16 ≤ 92 then gtc SG10.aR (1 / (2 * 512)) 2 (((j + k * 16 : ℕ) : ℝ) / 512) else 0))| ≤ ((27029143 : ℝ) / 250000000000000000000) := by
  have hpbd := sp_A_10_pbd_2; simp only [Bool.and_eq_true] at hpbd
  have hjt : 282 + (j - 282) = j := by omega
  have hc := spatial_conv_sym_sound (G := SG10) (Q := 512) (stride := 16) (mOff := 0) (mirCnt := 0) (nSub := 97) (D := 92) (j0 := 282) (lenOut := 1510) (B := 65) (tol := 36893488147419103232) (cs := 256) (chunks := 6) (p := 2) (by omega) (by omega) (by omega) (by norm_num) (by omega) (by dsimp [SG10]; omega) (by norm_num) (by norm_num) (by norm_num) (fun k _ => by have := cb_lane (by omega) (by norm_num) g10_cp_bd k; rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun k _ => by have := cb_lane (by omega) (by norm_num) g10_cm_bd k; rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.1 d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.2 d) (Nat.pow_le_pow_right (by omega) (by omega))) SG10_l1 (by positivity) sp_A_10_phi_2 (fun k hk t ht hle => by dsimp [SG10] at hk; omega) (fun k hk t ht hle => by dsimp [SG10] at hk; omega) sp_A_10_conv_2 (j - 282) (by omega)
  rw [hjt] at hc; exact hc.trans (by push_cast; norm_num)
private lemma sp_A_10_Bp_3_sound {j : ℕ} (hj1 : 282 ≤ j) (hj2 : j < 1792) :
    |(laneInt 80 sp_A_10_Bp_3 sp_A_10_Bm_3 (j - 282) : ℝ) / 2 ^ 64 - ∑ k ∈ range SG10.len, SG10.cR k * ((if ((((j : ℕ) : ℤ) - ((k * 16 : ℕ) : ℤ)).natAbs) ≤ 92 then gtc SG10.aR (1 / (2 * 512)) 3 (((((j : ℕ) : ℤ) - ((k * 16 : ℕ) : ℤ) : ℤ) : ℝ) / 512) else 0) + (if j + k * 16 ≤ 92 then gtc SG10.aR (1 / (2 * 512)) 3 (((j + k * 16 : ℕ) : ℝ) / 512) else 0))| ≤ ((52816943 : ℝ) / 5000000000000000000000) := by
  have hpbd := sp_A_10_pbd_3; simp only [Bool.and_eq_true] at hpbd
  have hjt : 282 + (j - 282) = j := by omega
  have hc := spatial_conv_sym_sound (G := SG10) (Q := 512) (stride := 16) (mOff := 0) (mirCnt := 0) (nSub := 97) (D := 92) (j0 := 282) (lenOut := 1510) (B := 65) (tol := 36893488147419103232) (cs := 256) (chunks := 6) (p := 3) (by omega) (by omega) (by omega) (by norm_num) (by omega) (by dsimp [SG10]; omega) (by norm_num) (by norm_num) (by norm_num) (fun k _ => by have := cb_lane (by omega) (by norm_num) g10_cp_bd k; rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun k _ => by have := cb_lane (by omega) (by norm_num) g10_cm_bd k; rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.1 d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.2 d) (Nat.pow_le_pow_right (by omega) (by omega))) SG10_l1 (by positivity) sp_A_10_phi_3 (fun k hk t ht hle => by dsimp [SG10] at hk; omega) (fun k hk t ht hle => by dsimp [SG10] at hk; omega) sp_A_10_conv_3 (j - 282) (by omega)
  rw [hjt] at hc; exact hc.trans (by push_cast; norm_num)
private lemma sp_A_10_Bp_4_sound {j : ℕ} (hj1 : 282 ≤ j) (hj2 : j < 1792) :
    |(laneInt 80 sp_A_10_Bp_4 sp_A_10_Bm_4 (j - 282) : ℝ) / 2 ^ 64 - ∑ k ∈ range SG10.len, SG10.cR k * ((if ((((j : ℕ) : ℤ) - ((k * 16 : ℕ) : ℤ)).natAbs) ≤ 92 then gtc SG10.aR (1 / (2 * 512)) 4 (((((j : ℕ) : ℤ) - ((k * 16 : ℕ) : ℤ) : ℤ) : ℝ) / 512) else 0) + (if j + k * 16 ≤ 92 then gtc SG10.aR (1 / (2 * 512)) 4 (((j + k * 16 : ℕ) : ℝ) / 512) else 0))| ≤ ((197594249 : ℝ) / 250000000000000000000000) := by
  have hpbd := sp_A_10_pbd_4; simp only [Bool.and_eq_true] at hpbd
  have hjt : 282 + (j - 282) = j := by omega
  have hc := spatial_conv_sym_sound (G := SG10) (Q := 512) (stride := 16) (mOff := 0) (mirCnt := 0) (nSub := 97) (D := 92) (j0 := 282) (lenOut := 1510) (B := 65) (tol := 36893488147419103232) (cs := 256) (chunks := 6) (p := 4) (by omega) (by omega) (by omega) (by norm_num) (by omega) (by dsimp [SG10]; omega) (by norm_num) (by norm_num) (by norm_num) (fun k _ => by have := cb_lane (by omega) (by norm_num) g10_cp_bd k; rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun k _ => by have := cb_lane (by omega) (by norm_num) g10_cm_bd k; rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.1 d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.2 d) (Nat.pow_le_pow_right (by omega) (by omega))) SG10_l1 (by positivity) sp_A_10_phi_4 (fun k hk t ht hle => by dsimp [SG10] at hk; omega) (fun k hk t ht hle => by dsimp [SG10] at hk; omega) sp_A_10_conv_4 (j - 282) (by omega)
  rw [hjt] at hc; exact hc.trans (by push_cast; norm_num)
private lemma sp_A_10_Bp_5_sound {j : ℕ} (hj1 : 282 ≤ j) (hj2 : j < 1792) :
    |(laneInt 80 sp_A_10_Bp_5 sp_A_10_Bm_5 (j - 282) : ℝ) / 2 ^ 64 - ∑ k ∈ range SG10.len, SG10.cR k * ((if ((((j : ℕ) : ℤ) - ((k * 16 : ℕ) : ℤ)).natAbs) ≤ 92 then gtc SG10.aR (1 / (2 * 512)) 5 (((((j : ℕ) : ℤ) - ((k * 16 : ℕ) : ℤ) : ℤ) : ℝ) / 512) else 0) + (if j + k * 16 ≤ 92 then gtc SG10.aR (1 / (2 * 512)) 5 (((j + k * 16 : ℕ) : ℝ) / 512) else 0))| ≤ ((257861437 : ℝ) / 5000000000000000000000000) := by
  have hpbd := sp_A_10_pbd_5; simp only [Bool.and_eq_true] at hpbd
  have hjt : 282 + (j - 282) = j := by omega
  have hc := spatial_conv_sym_sound (G := SG10) (Q := 512) (stride := 16) (mOff := 0) (mirCnt := 0) (nSub := 97) (D := 92) (j0 := 282) (lenOut := 1510) (B := 65) (tol := 36893488147419103232) (cs := 256) (chunks := 6) (p := 5) (by omega) (by omega) (by omega) (by norm_num) (by omega) (by dsimp [SG10]; omega) (by norm_num) (by norm_num) (by norm_num) (fun k _ => by have := cb_lane (by omega) (by norm_num) g10_cp_bd k; rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun k _ => by have := cb_lane (by omega) (by norm_num) g10_cm_bd k; rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.1 d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.2 d) (Nat.pow_le_pow_right (by omega) (by omega))) SG10_l1 (by positivity) sp_A_10_phi_5 (fun k hk t ht hle => by dsimp [SG10] at hk; omega) (fun k hk t ht hle => by dsimp [SG10] at hk; omega) sp_A_10_conv_5 (j - 282) (by omega)
  rw [hjt] at hc; exact hc.trans (by push_cast; norm_num)
private lemma sp_A_10_Bp_6_sound {j : ℕ} (hj1 : 282 ≤ j) (hj2 : j < 1792) :
    |(laneInt 80 sp_A_10_Bp_6 sp_A_10_Bm_6 (j - 282) : ℝ) / 2 ^ 64 - ∑ k ∈ range SG10.len, SG10.cR k * ((if ((((j : ℕ) : ℤ) - ((k * 16 : ℕ) : ℤ)).natAbs) ≤ 92 then gtc SG10.aR (1 / (2 * 512)) 6 (((((j : ℕ) : ℤ) - ((k * 16 : ℕ) : ℤ) : ℤ) : ℝ) / 512) else 0) + (if j + k * 16 ≤ 92 then gtc SG10.aR (1 / (2 * 512)) 6 (((j + k * 16 : ℕ) : ℝ) / 512) else 0))| ≤ ((574076803 : ℝ) / 100000000000000000000000000) := by
  have hpbd := sp_A_10_pbd_6; simp only [Bool.and_eq_true] at hpbd
  have hjt : 282 + (j - 282) = j := by omega
  have hc := spatial_conv_sym_sound (G := SG10) (Q := 512) (stride := 16) (mOff := 0) (mirCnt := 0) (nSub := 97) (D := 92) (j0 := 282) (lenOut := 1510) (B := 65) (tol := 36893488147419103232) (cs := 256) (chunks := 6) (p := 6) (by omega) (by omega) (by omega) (by norm_num) (by omega) (by dsimp [SG10]; omega) (by norm_num) (by norm_num) (by norm_num) (fun k _ => by have := cb_lane (by omega) (by norm_num) g10_cp_bd k; rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun k _ => by have := cb_lane (by omega) (by norm_num) g10_cm_bd k; rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.1 d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.2 d) (Nat.pow_le_pow_right (by omega) (by omega))) SG10_l1 (by positivity) sp_A_10_phi_6 (fun k hk t ht hle => by dsimp [SG10] at hk; omega) (fun k hk t ht hle => by dsimp [SG10] at hk; omega) sp_A_10_conv_6 (j - 282) (by omega)
  rw [hjt] at hc; exact hc.trans (by push_cast; norm_num)
private lemma sp_A_10_Bp_7_sound {j : ℕ} (hj1 : 282 ≤ j) (hj2 : j < 1792) :
    |(laneInt 80 sp_A_10_Bp_7 sp_A_10_Bm_7 (j - 282) : ℝ) / 2 ^ 64 - ∑ k ∈ range SG10.len, SG10.cR k * ((if ((((j : ℕ) : ℤ) - ((k * 16 : ℕ) : ℤ)).natAbs) ≤ 92 then gtc SG10.aR (1 / (2 * 512)) 7 (((((j : ℕ) : ℤ) - ((k * 16 : ℕ) : ℤ) : ℤ) : ℝ) / 512) else 0) + (if j + k * 16 ≤ 92 then gtc SG10.aR (1 / (2 * 512)) 7 (((j + k * 16 : ℕ) : ℝ) / 512) else 0))| ≤ ((178553999 : ℝ) / 50000000000000000000000000) := by
  have hpbd := sp_A_10_pbd_7; simp only [Bool.and_eq_true] at hpbd
  have hjt : 282 + (j - 282) = j := by omega
  have hc := spatial_conv_sym_sound (G := SG10) (Q := 512) (stride := 16) (mOff := 0) (mirCnt := 0) (nSub := 97) (D := 92) (j0 := 282) (lenOut := 1510) (B := 65) (tol := 36893488147419103232) (cs := 256) (chunks := 6) (p := 7) (by omega) (by omega) (by omega) (by norm_num) (by omega) (by dsimp [SG10]; omega) (by norm_num) (by norm_num) (by norm_num) (fun k _ => by have := cb_lane (by omega) (by norm_num) g10_cp_bd k; rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun k _ => by have := cb_lane (by omega) (by norm_num) g10_cm_bd k; rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.1 d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.2 d) (Nat.pow_le_pow_right (by omega) (by omega))) SG10_l1 (by positivity) sp_A_10_phi_7 (fun k hk t ht hle => by dsimp [SG10] at hk; omega) (fun k hk t ht hle => by dsimp [SG10] at hk; omega) sp_A_10_conv_7 (j - 282) (by omega)
  rw [hjt] at hc; exact hc.trans (by push_cast; norm_num)
private lemma sp_A_10_Bp_8_sound {j : ℕ} (hj1 : 282 ≤ j) (hj2 : j < 1792) :
    |(laneInt 80 sp_A_10_Bp_8 sp_A_10_Bm_8 (j - 282) : ℝ) / 2 ^ 64 - ∑ k ∈ range SG10.len, SG10.cR k * ((if ((((j : ℕ) : ℤ) - ((k * 16 : ℕ) : ℤ)).natAbs) ≤ 92 then gtc SG10.aR (1 / (2 * 512)) 8 (((((j : ℕ) : ℤ) - ((k * 16 : ℕ) : ℤ) : ℤ) : ℝ) / 512) else 0) + (if j + k * 16 ≤ 92 then gtc SG10.aR (1 / (2 * 512)) 8 (((j + k * 16 : ℕ) : ℝ) / 512) else 0))| ≤ ((305290929 : ℝ) / 100000000000000000000000000) := by
  have hpbd := sp_A_10_pbd_8; simp only [Bool.and_eq_true] at hpbd
  have hjt : 282 + (j - 282) = j := by omega
  have hc := spatial_conv_sym_sound (G := SG10) (Q := 512) (stride := 16) (mOff := 0) (mirCnt := 0) (nSub := 97) (D := 92) (j0 := 282) (lenOut := 1510) (B := 65) (tol := 36893488147419103232) (cs := 256) (chunks := 6) (p := 8) (by omega) (by omega) (by omega) (by norm_num) (by omega) (by dsimp [SG10]; omega) (by norm_num) (by norm_num) (by norm_num) (fun k _ => by have := cb_lane (by omega) (by norm_num) g10_cp_bd k; rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun k _ => by have := cb_lane (by omega) (by norm_num) g10_cm_bd k; rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.1 d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.2 d) (Nat.pow_le_pow_right (by omega) (by omega))) SG10_l1 (by positivity) sp_A_10_phi_8 (fun k hk t ht hle => by dsimp [SG10] at hk; omega) (fun k hk t ht hle => by dsimp [SG10] at hk; omega) sp_A_10_conv_8 (j - 282) (by omega)
  rw [hjt] at hc; exact hc.trans (by push_cast; norm_num)
private lemma sp_A_10_Bp_9_sound {j : ℕ} (hj1 : 282 ≤ j) (hj2 : j < 1792) :
    |(laneInt 80 sp_A_10_Bp_9 sp_A_10_Bm_9 (j - 282) : ℝ) / 2 ^ 64 - ∑ k ∈ range SG10.len, SG10.cR k * ((if ((((j : ℕ) : ℤ) - ((k * 16 : ℕ) : ℤ)).natAbs) ≤ 92 then gtc SG10.aR (1 / (2 * 512)) 9 (((((j : ℕ) : ℤ) - ((k * 16 : ℕ) : ℤ) : ℤ) : ℝ) / 512) else 0) + (if j + k * 16 ≤ 92 then gtc SG10.aR (1 / (2 * 512)) 9 (((j + k * 16 : ℕ) : ℝ) / 512) else 0))| ≤ ((10033367 : ℝ) / 3125000000000000000000000) := by
  have hpbd := sp_A_10_pbd_9; simp only [Bool.and_eq_true] at hpbd
  have hjt : 282 + (j - 282) = j := by omega
  have hc := spatial_conv_sym_sound (G := SG10) (Q := 512) (stride := 16) (mOff := 0) (mirCnt := 0) (nSub := 97) (D := 92) (j0 := 282) (lenOut := 1510) (B := 65) (tol := 36893488147419103232) (cs := 256) (chunks := 6) (p := 9) (by omega) (by omega) (by omega) (by norm_num) (by omega) (by dsimp [SG10]; omega) (by norm_num) (by norm_num) (by norm_num) (fun k _ => by have := cb_lane (by omega) (by norm_num) g10_cp_bd k; rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun k _ => by have := cb_lane (by omega) (by norm_num) g10_cm_bd k; rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.1 d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.2 d) (Nat.pow_le_pow_right (by omega) (by omega))) SG10_l1 (by positivity) sp_A_10_phi_9 (fun k hk t ht hle => by dsimp [SG10] at hk; omega) (fun k hk t ht hle => by dsimp [SG10] at hk; omega) sp_A_10_conv_9 (j - 282) (by omega)
  rw [hjt] at hc; exact hc.trans (by push_cast; norm_num)
theorem sp_A_10_sound {j : ℕ} (hj1 : 282 ≤ j) (hj2 : j < 1792) {u : ℝ} (hu : |u| ≤ 1) :
    |SG10.spatial ((j : ℝ) / 512 + u / (2 * 512)) -
      ∑ p ∈ range (9 + 1), (laneInt 80 (sp_A_10_BpFn p) (sp_A_10_BmFn p) (j - 282) : ℝ) / 2 ^ 64 * u ^ p| ≤ ((1660955323 : ℝ) / 2500000000000000000) := by
  have hBp_all : ∀ p ≤ 9, |(laneInt 80 (sp_A_10_BpFn p) (sp_A_10_BmFn p) (j - 282) : ℝ) / 2 ^ 64 - ∑ k ∈ range SG10.len, SG10.cR k * ((if ((((j : ℕ) : ℤ) - ((k * 16 : ℕ) : ℤ)).natAbs) ≤ 92 then gtc SG10.aR (1 / (2 * 512)) p (((((j : ℕ) : ℤ) - ((k * 16 : ℕ) : ℤ) : ℤ) : ℝ) / 512) else 0) + (if j + k * 16 ≤ 92 then gtc SG10.aR (1 / (2 * 512)) p (((j + k * 16 : ℕ) : ℝ) / 512) else 0))| ≤ (fun p => match p with | 0 => (((261222557 : ℝ) / 100000000000000000000)) | 1 => (((150121077 : ℝ) / 200000000000000000000)) | 2 => (((27029143 : ℝ) / 250000000000000000000)) | 3 => (((52816943 : ℝ) / 5000000000000000000000)) | 4 => (((197594249 : ℝ) / 250000000000000000000000)) | 5 => (((257861437 : ℝ) / 5000000000000000000000000)) | 6 => (((574076803 : ℝ) / 100000000000000000000000000)) | 7 => (((178553999 : ℝ) / 50000000000000000000000000)) | 8 => (((305290929 : ℝ) / 100000000000000000000000000)) | 9 => (((10033367 : ℝ) / 3125000000000000000000000)) | _ => 0) p := by
    intro p hp; match p with
    | 0 => exact sp_A_10_Bp_0_sound hj1 hj2
    | 1 => exact sp_A_10_Bp_1_sound hj1 hj2
    | 2 => exact sp_A_10_Bp_2_sound hj1 hj2
    | 3 => exact sp_A_10_Bp_3_sound hj1 hj2
    | 4 => exact sp_A_10_Bp_4_sound hj1 hj2
    | 5 => exact sp_A_10_Bp_5_sound hj1 hj2
    | 6 => exact sp_A_10_Bp_6_sound hj1 hj2
    | 7 => exact sp_A_10_Bp_7_sound hj1 hj2
    | 8 => exact sp_A_10_Bp_8_sound hj1 hj2
    | 9 => exact sp_A_10_Bp_9_sound hj1 hj2
    | _ + 10 => omega
  have hpi := pi_bounds
  have hgt := group_spatial_taylor (G := SG10) (Q := 512) (stride := 16) (D := 92) (m := 9) (η := 1 / (2 * 512)) (A := ((35477 : ℝ) / 125000)) (B := ((767069 : ℝ) / 1000000000)) rfl (by omega) (by omega) (by norm_num [SG10]) (by positivity) (by norm_num) (by simp only [SG10, SGroup.aR]; push_cast; linarith only [hpi.2]) (by simp only [SG10, SGroup.aR]; push_cast; linarith only [hpi.2]) SG10_l1 hBp_all hu
  have hec : ecoef ((35477 : ℝ) / 125000) ((767069 : ℝ) / 1000000000) (9 + 1) ≤ ((787999 : ℝ) / 400000000000000000) := by
    simpa using ecoef_le_of_rat ((35477 : ℚ) / 125000) ((767069 : ℚ) / 1000000000) ((787999 : ℚ) / 400000000000000000) (9 + 1) (by decide +kernel)
  have ht := exp_pi_le (by omega : 0 < 4096) (by positivity : 0 < 100000000000000000) c_sp_A_10_tail
  have ht' : Real.exp (-π * SG10.aR * ((92 + 1 : ℝ) / 512 - 1 / (2 * 512)) ^ 2) ≤ ((596699 : ℝ) / 100000000000000000) := by
    push_cast at ht
    rw [show -π * SG10.aR * ((92 + 1 : ℝ) / 512 - 1 / (2 * 512)) ^ 2 = π * ((((-34225) : ℝ) / 4096)) by simp [SG10, SGroup.aR]; ring]
    exact ht
  rw [show u / (2 * (512 : ℝ)) = 1 / (2 * 512) * u by ring]
  refine hgt.trans ?_
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  push_cast; linarith only [hec, ht']

end SignUnc.Swar
