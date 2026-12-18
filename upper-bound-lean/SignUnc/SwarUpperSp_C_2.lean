module

public import SignUnc.SwarUpperBase
public import SUCert.SwarSp_C_2
import SignUnc.SwarUpperSp_C_3

@[expose] public section

namespace SignUnc.Swar

open Finset BigOperators Real SignUnc SignUnc.Chk Ival.Ball

private lemma gtc_eq_base (a QR : ℝ) (p d : ℕ) :
    Real.exp (-π * a * ((d : ℝ) / QR) ^ 2) *
      ecoef (((0 + (d : ℤ) : ℤ) : ℝ) * (-2 * π * a * (1 / (2 * QR)) / QR)) (-π * a * (1 / (2 * QR)) ^ 2) p =
    gtc a (1 / (2 * QR)) p ((d : ℝ) / QR) := by
  unfold gtc; refine congrArg _ (congrArg (fun x => ecoef x _ _) ?_); push_cast; ring

noncomputable def sp_C_2_BpFn : ℕ → ℕ | 0 => sp_C_2_Bp_0 | 1 => sp_C_2_Bp_1 | 2 => sp_C_2_Bp_2 | 3 => sp_C_2_Bp_3 | 4 => sp_C_2_Bp_4 | 5 => sp_C_2_Bp_5 | 6 => sp_C_2_Bp_6 | 7 => sp_C_2_Bp_7 | 8 => sp_C_2_Bp_8 | 9 => sp_C_2_Bp_9 | _ => 0
noncomputable def sp_C_2_BmFn : ℕ → ℕ | 0 => sp_C_2_Bm_0 | 1 => sp_C_2_Bm_1 | 2 => sp_C_2_Bm_2 | 3 => sp_C_2_Bm_3 | 4 => sp_C_2_Bm_4 | 5 => sp_C_2_Bm_5 | 6 => sp_C_2_Bm_6 | 7 => sp_C_2_Bm_7 | 8 => sp_C_2_Bm_8 | 9 => sp_C_2_Bm_9 | _ => 0
lemma sp_C_2_B_bd (p t : ℕ) : lane 80 (sp_C_2_BpFn p) t < 2 ^ 74 ∧ lane 80 (sp_C_2_BmFn p) t < 2 ^ 74 := by
  match p with
  | 0 => have h := sp_C_2_pbd_0; simp only [Bool.and_eq_true] at h; exact ⟨lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.1.2 t) (Nat.pow_le_pow_right (by omega) (by omega)), lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.2 t) (Nat.pow_le_pow_right (by omega) (by omega))⟩
  | 1 => have h := sp_C_2_pbd_1; simp only [Bool.and_eq_true] at h; exact ⟨lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.1.2 t) (Nat.pow_le_pow_right (by omega) (by omega)), lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.2 t) (Nat.pow_le_pow_right (by omega) (by omega))⟩
  | 2 => have h := sp_C_2_pbd_2; simp only [Bool.and_eq_true] at h; exact ⟨lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.1.2 t) (Nat.pow_le_pow_right (by omega) (by omega)), lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.2 t) (Nat.pow_le_pow_right (by omega) (by omega))⟩
  | 3 => have h := sp_C_2_pbd_3; simp only [Bool.and_eq_true] at h; exact ⟨lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.1.2 t) (Nat.pow_le_pow_right (by omega) (by omega)), lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.2 t) (Nat.pow_le_pow_right (by omega) (by omega))⟩
  | 4 => have h := sp_C_2_pbd_4; simp only [Bool.and_eq_true] at h; exact ⟨lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.1.2 t) (Nat.pow_le_pow_right (by omega) (by omega)), lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.2 t) (Nat.pow_le_pow_right (by omega) (by omega))⟩
  | 5 => have h := sp_C_2_pbd_5; simp only [Bool.and_eq_true] at h; exact ⟨lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.1.2 t) (Nat.pow_le_pow_right (by omega) (by omega)), lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.2 t) (Nat.pow_le_pow_right (by omega) (by omega))⟩
  | 6 => have h := sp_C_2_pbd_6; simp only [Bool.and_eq_true] at h; exact ⟨lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.1.2 t) (Nat.pow_le_pow_right (by omega) (by omega)), lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.2 t) (Nat.pow_le_pow_right (by omega) (by omega))⟩
  | 7 => have h := sp_C_2_pbd_7; simp only [Bool.and_eq_true] at h; exact ⟨lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.1.2 t) (Nat.pow_le_pow_right (by omega) (by omega)), lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.2 t) (Nat.pow_le_pow_right (by omega) (by omega))⟩
  | 8 => have h := sp_C_2_pbd_8; simp only [Bool.and_eq_true] at h; exact ⟨lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.1.2 t) (Nat.pow_le_pow_right (by omega) (by omega)), lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.2 t) (Nat.pow_le_pow_right (by omega) (by omega))⟩
  | 9 => have h := sp_C_2_pbd_9; simp only [Bool.and_eq_true] at h; exact ⟨lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.1.2 t) (Nat.pow_le_pow_right (by omega) (by omega)), lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.2 t) (Nat.pow_le_pow_right (by omega) (by omega))⟩
  | _ + 10 => simp [sp_C_2_BpFn, sp_C_2_BmFn, lane_zero]
private lemma sp_C_2_phi0_sound : ∀ d ≤ 93, |(lane 80 sp_C_2_phip_0 d : ℝ) / 2 ^ 64 - Real.exp (-π * SG2.aR * ((d : ℝ) / 32) ^ 2)| ≤ ((160274897 : ℝ) / 5000000000000000000000) := by
  have hrec := sp_C_2_rec; simp only [Bool.and_eq_true, beq_iff_eq] at hrec
  have hd0 := exp_pi_near (by omega : 0 < 1024) c_sp_C_2_d0
  have hw := exp_pi_near (by omega : 0 < 512) c_sp_C_2_w
  have hdw := checkScaleConstW_of_forall 80 80 18333902816353844326 0 64 36893488147419103232 93 _ 0 _ 0 (fun j hj => by simpa using checkScaleConstChk_sound 256 80 80 18333902816353844326 0 64 36893488147419103232 1 0 93 _ 0 _ 0 hrec.1.2 j (by omega) (by omega))
  have hew := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 93 _ 0 _ 0 _ 0 (fun j hj => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 1 0 93 _ 0 _ 0 _ 0 hrec.2 j (by omega) (by omega))
  have her := exp_rec_cert_sound (W := 80) (P := 64) (N := 93) (tol := 36893488147419103232) (c := SG2.aR) (y0 := 0) (Δ := 1 / 32) (e0 := 16 / 2 ^ 64) (ew := 16 / 2 ^ 64) (by norm_num [SG2, SGroup.aR]) (by norm_num) (by norm_num) (by positivity) (by positivity) (by rw [hrec.1.1.1]; norm_num) (by rw [hrec.1.1.2]; convert hd0 using 3; simp [SG2, SGroup.aR]; ring) (by convert hw using 3; simp [SG2, SGroup.aR]; ring) hdw hew (by norm_num) (by norm_num)
  intro d hd; have h := her d hd; rw [zero_add, show (d : ℝ) * (1 / 32) = (d : ℝ) / 32 by ring] at h
  exact h.trans (by (have hdR : (d : ℝ) ≤ 93 := by exact_mod_cast hd); push_cast; linarith only [hdR])
private lemma sp_C_2_al : |(((0 : ℤ) - 56593902016227522 : ℤ) : ℝ) / 2 ^ 64 - (-2 * π * SG2.aR * (1 / (2 * 32)) / 32)| ≤ 16 / 2 ^ 64 := by
  have h := pi_mul_near (by omega : 0 < 1024) c_sp_C_2_al; convert h using 2; simp [SG2, SGroup.aR]; ring
private lemma sp_C_2_tb : |(((0 : ℤ) - 28296951008113761 : ℤ) : ℝ) / 2 ^ 64 - 2 * (-π * SG2.aR * (1 / (2 * 32)) ^ 2)| ≤ 16 / 2 ^ 64 := by
  have h := pi_mul_near (by omega : 0 < 2048) c_sp_C_2_tb; convert h using 2; simp [SG2, SGroup.aR]; ring
private lemma sp_C_2_phi_0 : ∀ d ≤ 93, |(laneInt 80 sp_C_2_phip_0 sp_C_2_phim_0 d : ℝ) / 2 ^ 64 - gtc SG2.aR (1 / (2 * 32)) 0 ((d : ℝ) / 32)| ≤ ((160274897 : ℝ) / 5000000000000000000000) := fun d hd => by
  simpa [gtc, sp_C_2_phim_0, laneInt, lane_zero] using sp_C_2_phi0_sound d hd
private lemma sp_C_2_phi_1 : ∀ d ≤ 93, |(laneInt 80 sp_C_2_phip_1 sp_C_2_phim_1 d : ℝ) / 2 ^ 64 - gtc SG2.aR (1 / (2 * 32)) 1 ((d : ℝ) / 32)| ≤ ((93073781 : ℝ) / 10000000000000000000000) := fun d hd => by
  have hpbd0 := sp_C_2_pbd_0; simp only [Bool.and_eq_true] at hpbd0
  have hes1 := checkEserStream_of_forall 80 64 1 36893488147419103232 0 56593902016227522 0 0 94 0 0 0 sp_C_2_phip_0 0 sp_C_2_phip_1 sp_C_2_phim_1 (fun k hk => by simpa using checkEserChk_sound 256 80 64 1 36893488147419103232 0 56593902016227522 0 0 1 0 94 0 0 0 _ _ _ _ sp_C_2_eser_1 k (by omega) (by omega))
  have hm := mul_idx_scale_sound (by omega : 0 < 1) hes1 sp_C_2_al (u := fun k => gtc SG2.aR (1 / (2 * 32)) 0 ((k : ℝ) / 32)) (δu := ((160274897 : ℝ) / 5000000000000000000000)) (Mu := (2 : ℝ) ^ 65 / 2 ^ 64 + ((160274897 : ℝ) / 5000000000000000000000)) (fun k hk => by simpa [sp_C_2_phim_0] using sp_C_2_phi_0 k (by omega)) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hpbd0.1.1.1 hpbd0.1.1.2 (sp_C_2_phi_0 k (by omega))) (by positivity) (by positivity) d (by omega)
  rw [show gtc SG2.aR (1 / (2 * 32)) 1 ((d : ℝ) / 32) = ((0 + (d : ℤ) : ℤ) : ℝ) * (-2 * π * SG2.aR * (1 / (2 * 32)) / 32) * gtc SG2.aR (1 / (2 * 32)) 0 ((d : ℝ) / 32) / (1 : ℕ) by simp [gtc]; ring]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)]
  have hdR : (d : ℝ) ≤ 93 := by exact_mod_cast hd
  norm_num; linarith only [hdR]
private lemma sp_C_2_phi_2 : ∀ d ≤ 93, |(laneInt 80 sp_C_2_phip_2 sp_C_2_phim_2 d : ℝ) / 2 ^ 64 - gtc SG2.aR (1 / (2 * 32)) 2 ((d : ℝ) / 32)| ≤ ((135458747 : ℝ) / 100000000000000000000000) := fun d hd => by
  have hp0 := sp_C_2_pbd_0; have hp1 := sp_C_2_pbd_1; simp only [Bool.and_eq_true] at hp0 hp1
  have hes := checkEserStream_of_forall 80 64 2 55340232221128654848 0 56593902016227522 0 28296951008113761 94 0 sp_C_2_phip_0 sp_C_2_phim_0 sp_C_2_phip_1 sp_C_2_phim_1 sp_C_2_phip_2 sp_C_2_phim_2 (fun k hk => by simpa using checkEserChk_sound 256 80 64 2 55340232221128654848 0 56593902016227522 0 28296951008113761 1 0 94 0 _ _ _ _ _ _ sp_C_2_eser_2 k (by omega) (by omega))
  have hm := eser_step_sound (p := 0) hes sp_C_2_al sp_C_2_tb (base := fun k => Real.exp (-π * SG2.aR * ((k : ℝ) / 32) ^ 2)) (δ0 := ((160274897 : ℝ) / 5000000000000000000000)) (δ1 := ((93073781 : ℝ) / 10000000000000000000000)) (M0 := (2 : ℝ) ^ 65 / 2 ^ 64 + ((160274897 : ℝ) / 5000000000000000000000)) (M1 := (2 : ℝ) ^ 59 / 2 ^ 64 + ((93073781 : ℝ) / 10000000000000000000000)) (fun k hk => by rw [gtc_eq_base]; exact sp_C_2_phi_0 k (by omega)) (fun k hk => by rw [gtc_eq_base]; exact sp_C_2_phi_1 k (by omega)) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp0.1.1.1 hp0.1.1.2 (by rw [gtc_eq_base]; exact sp_C_2_phi_0 k (by omega))) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp1.1.1.1 hp1.1.1.2 (by rw [gtc_eq_base]; exact sp_C_2_phi_1 k (by omega))) (by positivity) (by positivity) (by positivity) (by positivity) d (by omega)
  rw [← gtc_eq_base SG2.aR 32 2 d]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)]
  have hdR : (d : ℝ) ≤ 93 := by exact_mod_cast hd
  norm_num; linarith only [hdR]
private lemma sp_C_2_phi_3 : ∀ d ≤ 93, |(laneInt 80 sp_C_2_phip_3 sp_C_2_phim_3 d : ℝ) / 2 ^ 64 - gtc SG2.aR (1 / (2 * 32)) 3 ((d : ℝ) / 32)| ≤ ((33419777 : ℝ) / 250000000000000000000000) := fun d hd => by
  have hp0 := sp_C_2_pbd_1; have hp1 := sp_C_2_pbd_2; simp only [Bool.and_eq_true] at hp0 hp1
  have hes := checkEserStream_of_forall 80 64 3 55340232221128654848 0 56593902016227522 0 28296951008113761 94 0 sp_C_2_phip_1 sp_C_2_phim_1 sp_C_2_phip_2 sp_C_2_phim_2 sp_C_2_phip_3 sp_C_2_phim_3 (fun k hk => by simpa using checkEserChk_sound 256 80 64 3 55340232221128654848 0 56593902016227522 0 28296951008113761 1 0 94 0 _ _ _ _ _ _ sp_C_2_eser_3 k (by omega) (by omega))
  have hm := eser_step_sound (p := 1) hes sp_C_2_al sp_C_2_tb (base := fun k => Real.exp (-π * SG2.aR * ((k : ℝ) / 32) ^ 2)) (δ0 := ((93073781 : ℝ) / 10000000000000000000000)) (δ1 := ((135458747 : ℝ) / 100000000000000000000000)) (M0 := (2 : ℝ) ^ 59 / 2 ^ 64 + ((93073781 : ℝ) / 10000000000000000000000)) (M1 := (2 : ℝ) ^ 54 / 2 ^ 64 + ((135458747 : ℝ) / 100000000000000000000000)) (fun k hk => by rw [gtc_eq_base]; exact sp_C_2_phi_1 k (by omega)) (fun k hk => by rw [gtc_eq_base]; exact sp_C_2_phi_2 k (by omega)) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp0.1.1.1 hp0.1.1.2 (by rw [gtc_eq_base]; exact sp_C_2_phi_1 k (by omega))) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp1.1.1.1 hp1.1.1.2 (by rw [gtc_eq_base]; exact sp_C_2_phi_2 k (by omega))) (by positivity) (by positivity) (by positivity) (by positivity) d (by omega)
  rw [← gtc_eq_base SG2.aR 32 3 d]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)]
  have hdR : (d : ℝ) ≤ 93 := by exact_mod_cast hd
  norm_num; linarith only [hdR]
private lemma sp_C_2_phi_4 : ∀ d ≤ 93, |(laneInt 80 sp_C_2_phip_4 sp_C_2_phim_4 d : ℝ) / 2 ^ 64 - gtc SG2.aR (1 / (2 * 32)) 4 ((d : ℝ) / 32)| ≤ ((100959999 : ℝ) / 10000000000000000000000000) := fun d hd => by
  have hp0 := sp_C_2_pbd_2; have hp1 := sp_C_2_pbd_3; simp only [Bool.and_eq_true] at hp0 hp1
  have hes := checkEserStream_of_forall 80 64 4 55340232221128654848 0 56593902016227522 0 28296951008113761 94 0 sp_C_2_phip_2 sp_C_2_phim_2 sp_C_2_phip_3 sp_C_2_phim_3 sp_C_2_phip_4 sp_C_2_phim_4 (fun k hk => by simpa using checkEserChk_sound 256 80 64 4 55340232221128654848 0 56593902016227522 0 28296951008113761 1 0 94 0 _ _ _ _ _ _ sp_C_2_eser_4 k (by omega) (by omega))
  have hm := eser_step_sound (p := 2) hes sp_C_2_al sp_C_2_tb (base := fun k => Real.exp (-π * SG2.aR * ((k : ℝ) / 32) ^ 2)) (δ0 := ((135458747 : ℝ) / 100000000000000000000000)) (δ1 := ((33419777 : ℝ) / 250000000000000000000000)) (M0 := (2 : ℝ) ^ 54 / 2 ^ 64 + ((135458747 : ℝ) / 100000000000000000000000)) (M1 := (2 : ℝ) ^ 48 / 2 ^ 64 + ((33419777 : ℝ) / 250000000000000000000000)) (fun k hk => by rw [gtc_eq_base]; exact sp_C_2_phi_2 k (by omega)) (fun k hk => by rw [gtc_eq_base]; exact sp_C_2_phi_3 k (by omega)) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp0.1.1.1 hp0.1.1.2 (by rw [gtc_eq_base]; exact sp_C_2_phi_2 k (by omega))) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp1.1.1.1 hp1.1.1.2 (by rw [gtc_eq_base]; exact sp_C_2_phi_3 k (by omega))) (by positivity) (by positivity) (by positivity) (by positivity) d (by omega)
  rw [← gtc_eq_base SG2.aR 32 4 d]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)]
  have hdR : (d : ℝ) ≤ 93 := by exact_mod_cast hd
  norm_num; linarith only [hdR]
private lemma sp_C_2_phi_5 : ∀ d ≤ 93, |(laneInt 80 sp_C_2_phip_5 sp_C_2_phim_5 d : ℝ) / 2 ^ 64 - gtc SG2.aR (1 / (2 * 32)) 5 ((d : ℝ) / 32)| ≤ ((660509663 : ℝ) / 1000000000000000000000000000) := fun d hd => by
  have hp0 := sp_C_2_pbd_3; have hp1 := sp_C_2_pbd_4; simp only [Bool.and_eq_true] at hp0 hp1
  have hes := checkEserStream_of_forall 80 64 5 73786976294838206464 0 56593902016227522 0 28296951008113761 94 0 sp_C_2_phip_3 sp_C_2_phim_3 sp_C_2_phip_4 sp_C_2_phim_4 sp_C_2_phip_5 sp_C_2_phim_5 (fun k hk => by simpa using checkEserChk_sound 256 80 64 5 73786976294838206464 0 56593902016227522 0 28296951008113761 1 0 94 0 _ _ _ _ _ _ sp_C_2_eser_5 k (by omega) (by omega))
  have hm := eser_step_sound (p := 3) hes sp_C_2_al sp_C_2_tb (base := fun k => Real.exp (-π * SG2.aR * ((k : ℝ) / 32) ^ 2)) (δ0 := ((33419777 : ℝ) / 250000000000000000000000)) (δ1 := ((100959999 : ℝ) / 10000000000000000000000000)) (M0 := (2 : ℝ) ^ 48 / 2 ^ 64 + ((33419777 : ℝ) / 250000000000000000000000)) (M1 := (2 : ℝ) ^ 43 / 2 ^ 64 + ((100959999 : ℝ) / 10000000000000000000000000)) (fun k hk => by rw [gtc_eq_base]; exact sp_C_2_phi_3 k (by omega)) (fun k hk => by rw [gtc_eq_base]; exact sp_C_2_phi_4 k (by omega)) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp0.1.1.1 hp0.1.1.2 (by rw [gtc_eq_base]; exact sp_C_2_phi_3 k (by omega))) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp1.1.1.1 hp1.1.1.2 (by rw [gtc_eq_base]; exact sp_C_2_phi_4 k (by omega))) (by positivity) (by positivity) (by positivity) (by positivity) d (by omega)
  rw [← gtc_eq_base SG2.aR 32 5 d]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)]
  have hdR : (d : ℝ) ≤ 93 := by exact_mod_cast hd
  norm_num; linarith only [hdR]
private lemma sp_C_2_phi_6 : ∀ d ≤ 93, |(laneInt 80 sp_C_2_phip_6 sp_C_2_phim_6 d : ℝ) / 2 ^ 64 - gtc SG2.aR (1 / (2 * 32)) 6 ((d : ℝ) / 32)| ≤ ((70130903 : ℝ) / 1000000000000000000000000000) := fun d hd => by
  have hp0 := sp_C_2_pbd_4; have hp1 := sp_C_2_pbd_5; simp only [Bool.and_eq_true] at hp0 hp1
  have hes := checkEserStream_of_forall 80 64 6 73786976294838206464 0 56593902016227522 0 28296951008113761 94 0 sp_C_2_phip_4 sp_C_2_phim_4 sp_C_2_phip_5 sp_C_2_phim_5 sp_C_2_phip_6 sp_C_2_phim_6 (fun k hk => by simpa using checkEserChk_sound 256 80 64 6 73786976294838206464 0 56593902016227522 0 28296951008113761 1 0 94 0 _ _ _ _ _ _ sp_C_2_eser_6 k (by omega) (by omega))
  have hm := eser_step_sound (p := 4) hes sp_C_2_al sp_C_2_tb (base := fun k => Real.exp (-π * SG2.aR * ((k : ℝ) / 32) ^ 2)) (δ0 := ((100959999 : ℝ) / 10000000000000000000000000)) (δ1 := ((660509663 : ℝ) / 1000000000000000000000000000)) (M0 := (2 : ℝ) ^ 43 / 2 ^ 64 + ((100959999 : ℝ) / 10000000000000000000000000)) (M1 := (2 : ℝ) ^ 37 / 2 ^ 64 + ((660509663 : ℝ) / 1000000000000000000000000000)) (fun k hk => by rw [gtc_eq_base]; exact sp_C_2_phi_4 k (by omega)) (fun k hk => by rw [gtc_eq_base]; exact sp_C_2_phi_5 k (by omega)) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp0.1.1.1 hp0.1.1.2 (by rw [gtc_eq_base]; exact sp_C_2_phi_4 k (by omega))) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp1.1.1.1 hp1.1.1.2 (by rw [gtc_eq_base]; exact sp_C_2_phi_5 k (by omega))) (by positivity) (by positivity) (by positivity) (by positivity) d (by omega)
  rw [← gtc_eq_base SG2.aR 32 6 d]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)]
  have hdR : (d : ℝ) ≤ 93 := by exact_mod_cast hd
  norm_num; linarith only [hdR]
private lemma sp_C_2_phi_7 : ∀ d ≤ 93, |(laneInt 80 sp_C_2_phip_7 sp_C_2_phim_7 d : ℝ) / 2 ^ 64 - gtc SG2.aR (1 / (2 * 32)) 7 ((d : ℝ) / 32)| ≤ ((16689917 : ℝ) / 400000000000000000000000000) := fun d hd => by
  have hp0 := sp_C_2_pbd_5; have hp1 := sp_C_2_pbd_6; simp only [Bool.and_eq_true] at hp0 hp1
  have hes := checkEserStream_of_forall 80 64 7 92233720368547758080 0 56593902016227522 0 28296951008113761 94 0 sp_C_2_phip_5 sp_C_2_phim_5 sp_C_2_phip_6 sp_C_2_phim_6 sp_C_2_phip_7 sp_C_2_phim_7 (fun k hk => by simpa using checkEserChk_sound 256 80 64 7 92233720368547758080 0 56593902016227522 0 28296951008113761 1 0 94 0 _ _ _ _ _ _ sp_C_2_eser_7 k (by omega) (by omega))
  have hm := eser_step_sound (p := 5) hes sp_C_2_al sp_C_2_tb (base := fun k => Real.exp (-π * SG2.aR * ((k : ℝ) / 32) ^ 2)) (δ0 := ((660509663 : ℝ) / 1000000000000000000000000000)) (δ1 := ((70130903 : ℝ) / 1000000000000000000000000000)) (M0 := (2 : ℝ) ^ 37 / 2 ^ 64 + ((660509663 : ℝ) / 1000000000000000000000000000)) (M1 := (2 : ℝ) ^ 31 / 2 ^ 64 + ((70130903 : ℝ) / 1000000000000000000000000000)) (fun k hk => by rw [gtc_eq_base]; exact sp_C_2_phi_5 k (by omega)) (fun k hk => by rw [gtc_eq_base]; exact sp_C_2_phi_6 k (by omega)) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp0.1.1.1 hp0.1.1.2 (by rw [gtc_eq_base]; exact sp_C_2_phi_5 k (by omega))) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp1.1.1.1 hp1.1.1.2 (by rw [gtc_eq_base]; exact sp_C_2_phi_6 k (by omega))) (by positivity) (by positivity) (by positivity) (by positivity) d (by omega)
  rw [← gtc_eq_base SG2.aR 32 7 d]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)]
  have hdR : (d : ℝ) ≤ 93 := by exact_mod_cast hd
  norm_num; linarith only [hdR]
private lemma sp_C_2_phi_8 : ∀ d ≤ 93, |(laneInt 80 sp_C_2_phip_8 sp_C_2_phim_8 d : ℝ) / 2 ^ 64 - gtc SG2.aR (1 / (2 * 32)) 8 ((d : ℝ) / 32)| ≤ ((44228603 : ℝ) / 1250000000000000000000000000) := fun d hd => by
  have hp0 := sp_C_2_pbd_6; have hp1 := sp_C_2_pbd_7; simp only [Bool.and_eq_true] at hp0 hp1
  have hes := checkEserStream_of_forall 80 64 8 92233720368547758080 0 56593902016227522 0 28296951008113761 94 0 sp_C_2_phip_6 sp_C_2_phim_6 sp_C_2_phip_7 sp_C_2_phim_7 sp_C_2_phip_8 sp_C_2_phim_8 (fun k hk => by simpa using checkEserChk_sound 256 80 64 8 92233720368547758080 0 56593902016227522 0 28296951008113761 1 0 94 0 _ _ _ _ _ _ sp_C_2_eser_8 k (by omega) (by omega))
  have hm := eser_step_sound (p := 6) hes sp_C_2_al sp_C_2_tb (base := fun k => Real.exp (-π * SG2.aR * ((k : ℝ) / 32) ^ 2)) (δ0 := ((70130903 : ℝ) / 1000000000000000000000000000)) (δ1 := ((16689917 : ℝ) / 400000000000000000000000000)) (M0 := (2 : ℝ) ^ 31 / 2 ^ 64 + ((70130903 : ℝ) / 1000000000000000000000000000)) (M1 := (2 : ℝ) ^ 25 / 2 ^ 64 + ((16689917 : ℝ) / 400000000000000000000000000)) (fun k hk => by rw [gtc_eq_base]; exact sp_C_2_phi_6 k (by omega)) (fun k hk => by rw [gtc_eq_base]; exact sp_C_2_phi_7 k (by omega)) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp0.1.1.1 hp0.1.1.2 (by rw [gtc_eq_base]; exact sp_C_2_phi_6 k (by omega))) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp1.1.1.1 hp1.1.1.2 (by rw [gtc_eq_base]; exact sp_C_2_phi_7 k (by omega))) (by positivity) (by positivity) (by positivity) (by positivity) d (by omega)
  rw [← gtc_eq_base SG2.aR 32 8 d]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)]
  have hdR : (d : ℝ) ≤ 93 := by exact_mod_cast hd
  norm_num; linarith only [hdR]
private lemma sp_C_2_phi_9 : ∀ d ≤ 93, |(laneInt 80 sp_C_2_phip_9 sp_C_2_phim_9 d : ℝ) / 2 ^ 64 - gtc SG2.aR (1 / (2 * 32)) 9 ((d : ℝ) / 32)| ≤ ((186344509 : ℝ) / 5000000000000000000000000000) := fun d hd => by
  have hp0 := sp_C_2_pbd_7; have hp1 := sp_C_2_pbd_8; simp only [Bool.and_eq_true] at hp0 hp1
  have hes := checkEserStream_of_forall 80 64 9 110680464442257309696 0 56593902016227522 0 28296951008113761 94 0 sp_C_2_phip_7 sp_C_2_phim_7 sp_C_2_phip_8 sp_C_2_phim_8 sp_C_2_phip_9 sp_C_2_phim_9 (fun k hk => by simpa using checkEserChk_sound 256 80 64 9 110680464442257309696 0 56593902016227522 0 28296951008113761 1 0 94 0 _ _ _ _ _ _ sp_C_2_eser_9 k (by omega) (by omega))
  have hm := eser_step_sound (p := 7) hes sp_C_2_al sp_C_2_tb (base := fun k => Real.exp (-π * SG2.aR * ((k : ℝ) / 32) ^ 2)) (δ0 := ((16689917 : ℝ) / 400000000000000000000000000)) (δ1 := ((44228603 : ℝ) / 1250000000000000000000000000)) (M0 := (2 : ℝ) ^ 25 / 2 ^ 64 + ((16689917 : ℝ) / 400000000000000000000000000)) (M1 := (2 : ℝ) ^ 19 / 2 ^ 64 + ((44228603 : ℝ) / 1250000000000000000000000000)) (fun k hk => by rw [gtc_eq_base]; exact sp_C_2_phi_7 k (by omega)) (fun k hk => by rw [gtc_eq_base]; exact sp_C_2_phi_8 k (by omega)) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp0.1.1.1 hp0.1.1.2 (by rw [gtc_eq_base]; exact sp_C_2_phi_7 k (by omega))) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp1.1.1.1 hp1.1.1.2 (by rw [gtc_eq_base]; exact sp_C_2_phi_8 k (by omega))) (by positivity) (by positivity) (by positivity) (by positivity) d (by omega)
  rw [← gtc_eq_base SG2.aR 32 9 d]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)]
  have hdR : (d : ℝ) ≤ 93 := by exact_mod_cast hd
  norm_num; linarith only [hdR]
private lemma sp_C_2_Bp_0_sound {j : ℕ} (hj1 : 2048 ≤ j) (hj2 : j < 7168) :
    |(laneInt 80 sp_C_2_Bp_0 sp_C_2_Bm_0 (j - 2048) : ℝ) / 2 ^ 64 - ∑ k ∈ range SG2.len, SG2.cR k * ((if ((((j : ℕ) : ℤ) - ((k * 8 : ℕ) : ℤ)).natAbs) ≤ 93 then gtc SG2.aR (1 / (2 * 32)) 0 (((((j : ℕ) : ℤ) - ((k * 8 : ℕ) : ℤ) : ℤ) : ℝ) / 32) else 0) + (if j + k * 8 ≤ 93 then gtc SG2.aR (1 / (2 * 32)) 0 (((j + k * 8 : ℕ) : ℝ) / 32) else 0))| ≤ ((75177751 : ℝ) / 25000000000000000000) := by
  have hpbd := sp_C_2_pbd_0; simp only [Bool.and_eq_true] at hpbd
  have hjt : 2048 + (j - 2048) = j := by omega
  have hc := spatial_conv_nomir_sound (G := SG2) (Q := 32) (stride := 8) (kStart := 245) (nSub := 636) (D := 93) (j0 := 2048) (lenOut := 5120) (B := 65) (tol := 36893488147419103232) (cs := 256) (chunks := 20) (p := 0) (by omega) (by omega) (by norm_num) (by dsimp [SG2]; omega) (by norm_num) (by norm_num) (by omega) (by norm_num) (fun k _ => by have := cb_lane (by omega) (by norm_num) g2_cp_bd (245 + k); rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun k _ => by have := cb_lane (by omega) (by norm_num) g2_cm_bd (245 + k); rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.1 d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.2 d) (Nat.pow_le_pow_right (by omega) (by omega))) SG2_l1 (by positivity) sp_C_2_phi_0 (fun k hk => by omega) (fun k hk hkl => by dsimp [SG2] at hkl; omega) sp_C_2_conv_0 (j - 2048) (by omega)
  rw [hjt] at hc; exact hc.trans (by push_cast; norm_num)
private lemma sp_C_2_Bp_1_sound {j : ℕ} (hj1 : 2048 ≤ j) (hj2 : j < 7168) :
    |(laneInt 80 sp_C_2_Bp_1 sp_C_2_Bm_1 (j - 2048) : ℝ) / 2 ^ 64 - ∑ k ∈ range SG2.len, SG2.cR k * ((if ((((j : ℕ) : ℤ) - ((k * 8 : ℕ) : ℤ)).natAbs) ≤ 93 then gtc SG2.aR (1 / (2 * 32)) 1 (((((j : ℕ) : ℤ) - ((k * 8 : ℕ) : ℤ) : ℤ) : ℝ) / 32) else 0) + (if j + k * 8 ≤ 93 then gtc SG2.aR (1 / (2 * 32)) 1 (((j + k * 8 : ℕ) : ℝ) / 32) else 0))| ≤ ((873134629 : ℝ) / 1000000000000000000000) := by
  have hpbd := sp_C_2_pbd_1; simp only [Bool.and_eq_true] at hpbd
  have hjt : 2048 + (j - 2048) = j := by omega
  have hc := spatial_conv_nomir_sound (G := SG2) (Q := 32) (stride := 8) (kStart := 245) (nSub := 636) (D := 93) (j0 := 2048) (lenOut := 5120) (B := 64) (tol := 36893488147419103232) (cs := 256) (chunks := 20) (p := 1) (by omega) (by omega) (by norm_num) (by dsimp [SG2]; omega) (by norm_num) (by norm_num) (by omega) (by norm_num) (fun k _ => by have := cb_lane (by omega) (by norm_num) g2_cp_bd (245 + k); rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun k _ => by have := cb_lane (by omega) (by norm_num) g2_cm_bd (245 + k); rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.1 d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.2 d) (Nat.pow_le_pow_right (by omega) (by omega))) SG2_l1 (by positivity) sp_C_2_phi_1 (fun k hk => by omega) (fun k hk hkl => by dsimp [SG2] at hkl; omega) sp_C_2_conv_1 (j - 2048) (by omega)
  rw [hjt] at hc; exact hc.trans (by push_cast; norm_num)
private lemma sp_C_2_Bp_2_sound {j : ℕ} (hj1 : 2048 ≤ j) (hj2 : j < 7168) :
    |(laneInt 80 sp_C_2_Bp_2 sp_C_2_Bm_2 (j - 2048) : ℝ) / 2 ^ 64 - ∑ k ∈ range SG2.len, SG2.cR k * ((if ((((j : ℕ) : ℤ) - ((k * 8 : ℕ) : ℤ)).natAbs) ≤ 93 then gtc SG2.aR (1 / (2 * 32)) 2 (((((j : ℕ) : ℤ) - ((k * 8 : ℕ) : ℤ) : ℤ) : ℝ) / 32) else 0) + (if j + k * 8 ≤ 93 then gtc SG2.aR (1 / (2 * 32)) 2 (((j + k * 8 : ℕ) : ℝ) / 32) else 0))| ≤ ((5083013 : ℝ) / 40000000000000000000) := by
  have hpbd := sp_C_2_pbd_2; simp only [Bool.and_eq_true] at hpbd
  have hjt : 2048 + (j - 2048) = j := by omega
  have hc := spatial_conv_nomir_sound (G := SG2) (Q := 32) (stride := 8) (kStart := 245) (nSub := 636) (D := 93) (j0 := 2048) (lenOut := 5120) (B := 64) (tol := 36893488147419103232) (cs := 256) (chunks := 20) (p := 2) (by omega) (by omega) (by norm_num) (by dsimp [SG2]; omega) (by norm_num) (by norm_num) (by omega) (by norm_num) (fun k _ => by have := cb_lane (by omega) (by norm_num) g2_cp_bd (245 + k); rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun k _ => by have := cb_lane (by omega) (by norm_num) g2_cm_bd (245 + k); rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.1 d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.2 d) (Nat.pow_le_pow_right (by omega) (by omega))) SG2_l1 (by positivity) sp_C_2_phi_2 (fun k hk => by omega) (fun k hk hkl => by dsimp [SG2] at hkl; omega) sp_C_2_conv_2 (j - 2048) (by omega)
  rw [hjt] at hc; exact hc.trans (by push_cast; norm_num)
private lemma sp_C_2_Bp_3_sound {j : ℕ} (hj1 : 2048 ≤ j) (hj2 : j < 7168) :
    |(laneInt 80 sp_C_2_Bp_3 sp_C_2_Bm_3 (j - 2048) : ℝ) / 2 ^ 64 - ∑ k ∈ range SG2.len, SG2.cR k * ((if ((((j : ℕ) : ℤ) - ((k * 8 : ℕ) : ℤ)).natAbs) ≤ 93 then gtc SG2.aR (1 / (2 * 32)) 3 (((((j : ℕ) : ℤ) - ((k * 8 : ℕ) : ℤ) : ℤ) : ℝ) / 32) else 0) + (if j + k * 8 ≤ 93 then gtc SG2.aR (1 / (2 * 32)) 3 (((j + k * 8 : ℕ) : ℝ) / 32) else 0))| ≤ ((125406803 : ℝ) / 10000000000000000000000) := by
  have hpbd := sp_C_2_pbd_3; simp only [Bool.and_eq_true] at hpbd
  have hjt : 2048 + (j - 2048) = j := by omega
  have hc := spatial_conv_nomir_sound (G := SG2) (Q := 32) (stride := 8) (kStart := 245) (nSub := 636) (D := 93) (j0 := 2048) (lenOut := 5120) (B := 64) (tol := 36893488147419103232) (cs := 256) (chunks := 20) (p := 3) (by omega) (by omega) (by norm_num) (by dsimp [SG2]; omega) (by norm_num) (by norm_num) (by omega) (by norm_num) (fun k _ => by have := cb_lane (by omega) (by norm_num) g2_cp_bd (245 + k); rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun k _ => by have := cb_lane (by omega) (by norm_num) g2_cm_bd (245 + k); rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.1 d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.2 d) (Nat.pow_le_pow_right (by omega) (by omega))) SG2_l1 (by positivity) sp_C_2_phi_3 (fun k hk => by omega) (fun k hk hkl => by dsimp [SG2] at hkl; omega) sp_C_2_conv_3 (j - 2048) (by omega)
  rw [hjt] at hc; exact hc.trans (by push_cast; norm_num)
private lemma sp_C_2_Bp_4_sound {j : ℕ} (hj1 : 2048 ≤ j) (hj2 : j < 7168) :
    |(laneInt 80 sp_C_2_Bp_4 sp_C_2_Bm_4 (j - 2048) : ℝ) / 2 ^ 64 - ∑ k ∈ range SG2.len, SG2.cR k * ((if ((((j : ℕ) : ℤ) - ((k * 8 : ℕ) : ℤ)).natAbs) ≤ 93 then gtc SG2.aR (1 / (2 * 32)) 4 (((((j : ℕ) : ℤ) - ((k * 8 : ℕ) : ℤ) : ℤ) : ℝ) / 32) else 0) + (if j + k * 8 ≤ 93 then gtc SG2.aR (1 / (2 * 32)) 4 (((j + k * 8 : ℕ) : ℝ) / 32) else 0))| ≤ ((473612173 : ℝ) / 500000000000000000000000) := by
  have hpbd := sp_C_2_pbd_4; simp only [Bool.and_eq_true] at hpbd
  have hjt : 2048 + (j - 2048) = j := by omega
  have hc := spatial_conv_nomir_sound (G := SG2) (Q := 32) (stride := 8) (kStart := 245) (nSub := 636) (D := 93) (j0 := 2048) (lenOut := 5120) (B := 64) (tol := 36893488147419103232) (cs := 256) (chunks := 20) (p := 4) (by omega) (by omega) (by norm_num) (by dsimp [SG2]; omega) (by norm_num) (by norm_num) (by omega) (by norm_num) (fun k _ => by have := cb_lane (by omega) (by norm_num) g2_cp_bd (245 + k); rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun k _ => by have := cb_lane (by omega) (by norm_num) g2_cm_bd (245 + k); rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.1 d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.2 d) (Nat.pow_le_pow_right (by omega) (by omega))) SG2_l1 (by positivity) sp_C_2_phi_4 (fun k hk => by omega) (fun k hk hkl => by dsimp [SG2] at hkl; omega) sp_C_2_conv_4 (j - 2048) (by omega)
  rw [hjt] at hc; exact hc.trans (by push_cast; norm_num)
private lemma sp_C_2_Bp_5_sound {j : ℕ} (hj1 : 2048 ≤ j) (hj2 : j < 7168) :
    |(laneInt 80 sp_C_2_Bp_5 sp_C_2_Bm_5 (j - 2048) : ℝ) / 2 ^ 64 - ∑ k ∈ range SG2.len, SG2.cR k * ((if ((((j : ℕ) : ℤ) - ((k * 8 : ℕ) : ℤ)).natAbs) ≤ 93 then gtc SG2.aR (1 / (2 * 32)) 5 (((((j : ℕ) : ℤ) - ((k * 8 : ℕ) : ℤ) : ℤ) : ℝ) / 32) else 0) + (if j + k * 8 ≤ 93 then gtc SG2.aR (1 / (2 * 32)) 5 (((j + k * 8 : ℕ) : ℝ) / 32) else 0))| ≤ ((310357487 : ℝ) / 5000000000000000000000000) := by
  have hpbd := sp_C_2_pbd_5; simp only [Bool.and_eq_true] at hpbd
  have hjt : 2048 + (j - 2048) = j := by omega
  have hc := spatial_conv_nomir_sound (G := SG2) (Q := 32) (stride := 8) (kStart := 245) (nSub := 636) (D := 93) (j0 := 2048) (lenOut := 5120) (B := 64) (tol := 36893488147419103232) (cs := 256) (chunks := 20) (p := 5) (by omega) (by omega) (by norm_num) (by dsimp [SG2]; omega) (by norm_num) (by norm_num) (by omega) (by norm_num) (fun k _ => by have := cb_lane (by omega) (by norm_num) g2_cp_bd (245 + k); rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun k _ => by have := cb_lane (by omega) (by norm_num) g2_cm_bd (245 + k); rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.1 d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.2 d) (Nat.pow_le_pow_right (by omega) (by omega))) SG2_l1 (by positivity) sp_C_2_phi_5 (fun k hk => by omega) (fun k hk hkl => by dsimp [SG2] at hkl; omega) sp_C_2_conv_5 (j - 2048) (by omega)
  rw [hjt] at hc; exact hc.trans (by push_cast; norm_num)
private lemma sp_C_2_Bp_6_sound {j : ℕ} (hj1 : 2048 ≤ j) (hj2 : j < 7168) :
    |(laneInt 80 sp_C_2_Bp_6 sp_C_2_Bm_6 (j - 2048) : ℝ) / 2 ^ 64 - ∑ k ∈ range SG2.len, SG2.cR k * ((if ((((j : ℕ) : ℤ) - ((k * 8 : ℕ) : ℤ)).natAbs) ≤ 93 then gtc SG2.aR (1 / (2 * 32)) 6 (((((j : ℕ) : ℤ) - ((k * 8 : ℕ) : ℤ) : ℤ) : ℝ) / 32) else 0) + (if j + k * 8 ≤ 93 then gtc SG2.aR (1 / (2 * 32)) 6 (((j + k * 8 : ℕ) : ℝ) / 32) else 0))| ≤ ((668747091 : ℝ) / 100000000000000000000000000) := by
  have hpbd := sp_C_2_pbd_6; simp only [Bool.and_eq_true] at hpbd
  have hjt : 2048 + (j - 2048) = j := by omega
  have hc := spatial_conv_nomir_sound (G := SG2) (Q := 32) (stride := 8) (kStart := 245) (nSub := 636) (D := 93) (j0 := 2048) (lenOut := 5120) (B := 64) (tol := 36893488147419103232) (cs := 256) (chunks := 20) (p := 6) (by omega) (by omega) (by norm_num) (by dsimp [SG2]; omega) (by norm_num) (by norm_num) (by omega) (by norm_num) (fun k _ => by have := cb_lane (by omega) (by norm_num) g2_cp_bd (245 + k); rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun k _ => by have := cb_lane (by omega) (by norm_num) g2_cm_bd (245 + k); rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.1 d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.2 d) (Nat.pow_le_pow_right (by omega) (by omega))) SG2_l1 (by positivity) sp_C_2_phi_6 (fun k hk => by omega) (fun k hk hkl => by dsimp [SG2] at hkl; omega) sp_C_2_conv_6 (j - 2048) (by omega)
  rw [hjt] at hc; exact hc.trans (by push_cast; norm_num)
private lemma sp_C_2_Bp_7_sound {j : ℕ} (hj1 : 2048 ≤ j) (hj2 : j < 7168) :
    |(laneInt 80 sp_C_2_Bp_7 sp_C_2_Bm_7 (j - 2048) : ℝ) / 2 ^ 64 - ∑ k ∈ range SG2.len, SG2.cR k * ((if ((((j : ℕ) : ℤ) - ((k * 8 : ℕ) : ℤ)).natAbs) ≤ 93 then gtc SG2.aR (1 / (2 * 32)) 7 (((((j : ℕ) : ℤ) - ((k * 8 : ℕ) : ℤ) : ℤ) : ℝ) / 32) else 0) + (if j + k * 8 ≤ 93 then gtc SG2.aR (1 / (2 * 32)) 7 (((j + k * 8 : ℕ) : ℝ) / 32) else 0))| ≤ ((201133253 : ℝ) / 50000000000000000000000000) := by
  have hpbd := sp_C_2_pbd_7; simp only [Bool.and_eq_true] at hpbd
  have hjt : 2048 + (j - 2048) = j := by omega
  have hc := spatial_conv_nomir_sound (G := SG2) (Q := 32) (stride := 8) (kStart := 245) (nSub := 636) (D := 93) (j0 := 2048) (lenOut := 5120) (B := 64) (tol := 36893488147419103232) (cs := 256) (chunks := 20) (p := 7) (by omega) (by omega) (by norm_num) (by dsimp [SG2]; omega) (by norm_num) (by norm_num) (by omega) (by norm_num) (fun k _ => by have := cb_lane (by omega) (by norm_num) g2_cp_bd (245 + k); rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun k _ => by have := cb_lane (by omega) (by norm_num) g2_cm_bd (245 + k); rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.1 d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.2 d) (Nat.pow_le_pow_right (by omega) (by omega))) SG2_l1 (by positivity) sp_C_2_phi_7 (fun k hk => by omega) (fun k hk hkl => by dsimp [SG2] at hkl; omega) sp_C_2_conv_7 (j - 2048) (by omega)
  rw [hjt] at hc; exact hc.trans (by push_cast; norm_num)
private lemma sp_C_2_Bp_8_sound {j : ℕ} (hj1 : 2048 ≤ j) (hj2 : j < 7168) :
    |(laneInt 80 sp_C_2_Bp_8 sp_C_2_Bm_8 (j - 2048) : ℝ) / 2 ^ 64 - ∑ k ∈ range SG2.len, SG2.cR k * ((if ((((j : ℕ) : ℤ) - ((k * 8 : ℕ) : ℤ)).natAbs) ≤ 93 then gtc SG2.aR (1 / (2 * 32)) 8 (((((j : ℕ) : ℤ) - ((k * 8 : ℕ) : ℤ) : ℤ) : ℝ) / 32) else 0) + (if j + k * 8 ≤ 93 then gtc SG2.aR (1 / (2 * 32)) 8 (((j + k * 8 : ℕ) : ℝ) / 32) else 0))| ≤ ((42846551 : ℝ) / 12500000000000000000000000) := by
  have hpbd := sp_C_2_pbd_8; simp only [Bool.and_eq_true] at hpbd
  have hjt : 2048 + (j - 2048) = j := by omega
  have hc := spatial_conv_nomir_sound (G := SG2) (Q := 32) (stride := 8) (kStart := 245) (nSub := 636) (D := 93) (j0 := 2048) (lenOut := 5120) (B := 64) (tol := 36893488147419103232) (cs := 256) (chunks := 20) (p := 8) (by omega) (by omega) (by norm_num) (by dsimp [SG2]; omega) (by norm_num) (by norm_num) (by omega) (by norm_num) (fun k _ => by have := cb_lane (by omega) (by norm_num) g2_cp_bd (245 + k); rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun k _ => by have := cb_lane (by omega) (by norm_num) g2_cm_bd (245 + k); rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.1 d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.2 d) (Nat.pow_le_pow_right (by omega) (by omega))) SG2_l1 (by positivity) sp_C_2_phi_8 (fun k hk => by omega) (fun k hk hkl => by dsimp [SG2] at hkl; omega) sp_C_2_conv_8 (j - 2048) (by omega)
  rw [hjt] at hc; exact hc.trans (by push_cast; norm_num)
private lemma sp_C_2_Bp_9_sound {j : ℕ} (hj1 : 2048 ≤ j) (hj2 : j < 7168) :
    |(laneInt 80 sp_C_2_Bp_9 sp_C_2_Bm_9 (j - 2048) : ℝ) / 2 ^ 64 - ∑ k ∈ range SG2.len, SG2.cR k * ((if ((((j : ℕ) : ℤ) - ((k * 8 : ℕ) : ℤ)).natAbs) ≤ 93 then gtc SG2.aR (1 / (2 * 32)) 9 (((((j : ℕ) : ℤ) - ((k * 8 : ℕ) : ℤ) : ℤ) : ℝ) / 32) else 0) + (if j + k * 8 ≤ 93 then gtc SG2.aR (1 / (2 * 32)) 9 (((j + k * 8 : ℕ) : ℝ) / 32) else 0))| ≤ ((180232673 : ℝ) / 50000000000000000000000000) := by
  have hpbd := sp_C_2_pbd_9; simp only [Bool.and_eq_true] at hpbd
  have hjt : 2048 + (j - 2048) = j := by omega
  have hc := spatial_conv_nomir_sound (G := SG2) (Q := 32) (stride := 8) (kStart := 245) (nSub := 636) (D := 93) (j0 := 2048) (lenOut := 5120) (B := 64) (tol := 36893488147419103232) (cs := 256) (chunks := 20) (p := 9) (by omega) (by omega) (by norm_num) (by dsimp [SG2]; omega) (by norm_num) (by norm_num) (by omega) (by norm_num) (fun k _ => by have := cb_lane (by omega) (by norm_num) g2_cp_bd (245 + k); rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun k _ => by have := cb_lane (by omega) (by norm_num) g2_cm_bd (245 + k); rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.1 d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.2 d) (Nat.pow_le_pow_right (by omega) (by omega))) SG2_l1 (by positivity) sp_C_2_phi_9 (fun k hk => by omega) (fun k hk hkl => by dsimp [SG2] at hkl; omega) sp_C_2_conv_9 (j - 2048) (by omega)
  rw [hjt] at hc; exact hc.trans (by push_cast; norm_num)
theorem sp_C_2_sound {j : ℕ} (hj1 : 2048 ≤ j) (hj2 : j < 7168) {u : ℝ} (hu : |u| ≤ 1) :
    |SG2.spatial ((j : ℝ) / 32 + u / (2 * 32)) -
      ∑ p ∈ range (9 + 1), (laneInt 80 (sp_C_2_BpFn p) (sp_C_2_BmFn p) (j - 2048) : ℝ) / 2 ^ 64 * u ^ p| ≤ ((4170453 : ℝ) / 4000000000000000) := by
  have hBp_all : ∀ p ≤ 9, |(laneInt 80 (sp_C_2_BpFn p) (sp_C_2_BmFn p) (j - 2048) : ℝ) / 2 ^ 64 - ∑ k ∈ range SG2.len, SG2.cR k * ((if ((((j : ℕ) : ℤ) - ((k * 8 : ℕ) : ℤ)).natAbs) ≤ 93 then gtc SG2.aR (1 / (2 * 32)) p (((((j : ℕ) : ℤ) - ((k * 8 : ℕ) : ℤ) : ℤ) : ℝ) / 32) else 0) + (if j + k * 8 ≤ 93 then gtc SG2.aR (1 / (2 * 32)) p (((j + k * 8 : ℕ) : ℝ) / 32) else 0))| ≤ (fun p => match p with | 0 => (((75177751 : ℝ) / 25000000000000000000)) | 1 => (((873134629 : ℝ) / 1000000000000000000000)) | 2 => (((5083013 : ℝ) / 40000000000000000000)) | 3 => (((125406803 : ℝ) / 10000000000000000000000)) | 4 => (((473612173 : ℝ) / 500000000000000000000000)) | 5 => (((310357487 : ℝ) / 5000000000000000000000000)) | 6 => (((668747091 : ℝ) / 100000000000000000000000000)) | 7 => (((201133253 : ℝ) / 50000000000000000000000000)) | 8 => (((42846551 : ℝ) / 12500000000000000000000000)) | 9 => (((180232673 : ℝ) / 50000000000000000000000000)) | _ => 0) p := by
    intro p hp; match p with
    | 0 => exact sp_C_2_Bp_0_sound hj1 hj2
    | 1 => exact sp_C_2_Bp_1_sound hj1 hj2
    | 2 => exact sp_C_2_Bp_2_sound hj1 hj2
    | 3 => exact sp_C_2_Bp_3_sound hj1 hj2
    | 4 => exact sp_C_2_Bp_4_sound hj1 hj2
    | 5 => exact sp_C_2_Bp_5_sound hj1 hj2
    | 6 => exact sp_C_2_Bp_6_sound hj1 hj2
    | 7 => exact sp_C_2_Bp_7_sound hj1 hj2
    | 8 => exact sp_C_2_Bp_8_sound hj1 hj2
    | 9 => exact sp_C_2_Bp_9_sound hj1 hj2
    | _ + 10 => omega
  have hpi := pi_bounds
  have hgt := group_spatial_taylor (G := SG2) (Q := 32) (stride := 8) (D := 93) (m := 9) (η := 1 / (2 * 32)) (A := ((57377 : ℝ) / 200000)) (B := ((767069 : ℝ) / 1000000000)) rfl (by omega) (by omega) (by norm_num [SG2]) (by positivity) (by norm_num) (by simp only [SG2, SGroup.aR]; push_cast; linarith only [hpi.2]) (by simp only [SG2, SGroup.aR]; push_cast; linarith only [hpi.2]) SG2_l1 hBp_all hu
  have hec : ecoef ((57377 : ℝ) / 200000) ((767069 : ℝ) / 1000000000) (9 + 1) ≤ ((2163227 : ℝ) / 1000000000000000000) := by
    simpa using ecoef_le_of_rat ((57377 : ℚ) / 200000) ((767069 : ℚ) / 1000000000) ((2163227 : ℚ) / 1000000000000000000) (9 + 1) (by decide +kernel)
  have ht := exp_pi_le (by omega : 0 < 4096) (by positivity : 0 < 100000000000000000) c_sp_C_2_tail
  have ht' : Real.exp (-π * SG2.aR * ((93 + 1 : ℝ) / 32 - 1 / (2 * 32)) ^ 2) ≤ ((337233 : ℝ) / 100000000000000000) := by
    push_cast at ht
    rw [show -π * SG2.aR * ((93 + 1 : ℝ) / 32 - 1 / (2 * 32)) ^ 2 = π * ((((-34969) : ℝ) / 4096)) by simp [SG2, SGroup.aR]; ring]
    exact ht
  rw [show u / (2 * (32 : ℝ)) = 1 / (2 * 32) * u by ring]
  refine hgt.trans ?_
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  push_cast; linarith only [hec, ht']

end SignUnc.Swar
