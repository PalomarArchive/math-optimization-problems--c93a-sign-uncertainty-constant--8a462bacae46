module

public import SignUnc.SwarUpperBase
public import SUCert.SwarSp_A_4
import SignUnc.SwarUpperSp_A_3

@[expose] public section

namespace SignUnc.Swar

open Finset BigOperators Real SignUnc SignUnc.Chk Ival.Ball

private lemma gtc_eq_base (a QR : ℝ) (p d : ℕ) :
    Real.exp (-π * a * ((d : ℝ) / QR) ^ 2) *
      ecoef (((0 + (d : ℤ) : ℤ) : ℝ) * (-2 * π * a * (1 / (2 * QR)) / QR)) (-π * a * (1 / (2 * QR)) ^ 2) p =
    gtc a (1 / (2 * QR)) p ((d : ℝ) / QR) := by
  unfold gtc; refine congrArg _ (congrArg (fun x => ecoef x _ _) ?_); push_cast; ring

noncomputable def sp_A_4_BpFn : ℕ → ℕ | 0 => sp_A_4_Bp_0 | 1 => sp_A_4_Bp_1 | 2 => sp_A_4_Bp_2 | 3 => sp_A_4_Bp_3 | 4 => sp_A_4_Bp_4 | 5 => sp_A_4_Bp_5 | _ => 0
noncomputable def sp_A_4_BmFn : ℕ → ℕ | 0 => sp_A_4_Bm_0 | 1 => sp_A_4_Bm_1 | 2 => sp_A_4_Bm_2 | 3 => sp_A_4_Bm_3 | 4 => sp_A_4_Bm_4 | 5 => sp_A_4_Bm_5 | _ => 0
lemma sp_A_4_B_bd (p t : ℕ) : lane 80 (sp_A_4_BpFn p) t < 2 ^ 74 ∧ lane 80 (sp_A_4_BmFn p) t < 2 ^ 74 := by
  match p with
  | 0 => have h := sp_A_4_pbd_0; simp only [Bool.and_eq_true] at h; exact ⟨lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.1.2 t) (Nat.pow_le_pow_right (by omega) (by omega)), lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.2 t) (Nat.pow_le_pow_right (by omega) (by omega))⟩
  | 1 => have h := sp_A_4_pbd_1; simp only [Bool.and_eq_true] at h; exact ⟨lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.1.2 t) (Nat.pow_le_pow_right (by omega) (by omega)), lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.2 t) (Nat.pow_le_pow_right (by omega) (by omega))⟩
  | 2 => have h := sp_A_4_pbd_2; simp only [Bool.and_eq_true] at h; exact ⟨lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.1.2 t) (Nat.pow_le_pow_right (by omega) (by omega)), lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.2 t) (Nat.pow_le_pow_right (by omega) (by omega))⟩
  | 3 => have h := sp_A_4_pbd_3; simp only [Bool.and_eq_true] at h; exact ⟨lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.1.2 t) (Nat.pow_le_pow_right (by omega) (by omega)), lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.2 t) (Nat.pow_le_pow_right (by omega) (by omega))⟩
  | 4 => have h := sp_A_4_pbd_4; simp only [Bool.and_eq_true] at h; exact ⟨lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.1.2 t) (Nat.pow_le_pow_right (by omega) (by omega)), lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.2 t) (Nat.pow_le_pow_right (by omega) (by omega))⟩
  | 5 => have h := sp_A_4_pbd_5; simp only [Bool.and_eq_true] at h; exact ⟨lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.1.2 t) (Nat.pow_le_pow_right (by omega) (by omega)), lt_of_lt_of_le (cb_lane (by omega) (by norm_num) h.2 t) (Nat.pow_le_pow_right (by omega) (by omega))⟩
  | _ + 6 => simp [sp_A_4_BpFn, sp_A_4_BmFn, lane_zero]
lemma sp_A_4_phi0_sound : ∀ d ≤ 742, |(lane 80 sp_A_4_phip_0 d : ℝ) / 2 ^ 64 - Real.exp (-π * SG4.aR * ((d : ℝ) / 512) ^ 2)| ≤ ((203090561 : ℝ) / 100000000000000000000) := by
  have hrec := sp_A_4_rec; simp only [Bool.and_eq_true, beq_iff_eq] at hrec
  have hd0 := exp_pi_near (by omega : 0 < 65536) c_sp_A_4_d0
  have hw := exp_pi_near (by omega : 0 < 32768) c_sp_A_4_w
  have hdw := checkScaleConstW_of_forall 80 80 18444975599048091455 0 64 36893488147419103232 742 _ 0 _ 0 (fun j hj => by simpa using checkScaleConstChk_sound 256 80 80 18444975599048091455 0 64 36893488147419103232 3 0 742 _ 0 _ 0 hrec.1.2 j (by omega) (by omega))
  have hew := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 742 _ 0 _ 0 _ 0 (fun j hj => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 3 0 742 _ 0 _ 0 _ 0 hrec.2 j (by omega) (by omega))
  have her := exp_rec_cert_sound (W := 80) (P := 64) (N := 742) (tol := 36893488147419103232) (c := SG4.aR) (y0 := 0) (Δ := 1 / 512) (e0 := 16 / 2 ^ 64) (ew := 16 / 2 ^ 64) (by norm_num [SG4, SGroup.aR]) (by norm_num) (by norm_num) (by positivity) (by positivity) (by rw [hrec.1.1.1]; norm_num) (by rw [hrec.1.1.2]; convert hd0 using 3; simp [SG4, SGroup.aR]; ring) (by convert hw using 3; simp [SG4, SGroup.aR]; ring) hdw hew (by norm_num) (by norm_num)
  intro d hd; have h := her d hd; rw [zero_add, show (d : ℝ) * (1 / 512) = (d : ℝ) / 512 by ring] at h
  exact h.trans (by (have hdR : (d : ℝ) ≤ 742 := by exact_mod_cast hd); push_cast; linarith only [hdR])
private lemma sp_A_4_al : |(((0 : ℤ) - 884279719003555 : ℤ) : ℝ) / 2 ^ 64 - (-2 * π * SG4.aR * (1 / (2 * 512)) / 512)| ≤ 16 / 2 ^ 64 := by
  have h := pi_mul_near (by omega : 0 < 65536) c_sp_A_4_al; convert h using 2; simp [SG4, SGroup.aR]; ring
private lemma sp_A_4_tb : |(((0 : ℤ) - 442139859501778 : ℤ) : ℝ) / 2 ^ 64 - 2 * (-π * SG4.aR * (1 / (2 * 512)) ^ 2)| ≤ 16 / 2 ^ 64 := by
  have h := pi_mul_near (by omega : 0 < 131072) c_sp_A_4_tb; convert h using 2; simp [SG4, SGroup.aR]; ring
private lemma sp_A_4_phi_0 : ∀ d ≤ 742, |(laneInt 80 sp_A_4_phip_0 sp_A_4_phim_0 d : ℝ) / 2 ^ 64 - gtc SG4.aR (1 / (2 * 512)) 0 ((d : ℝ) / 512)| ≤ ((203090561 : ℝ) / 100000000000000000000) := fun d hd => by
  simpa [gtc, sp_A_4_phim_0, laneInt, lane_zero] using sp_A_4_phi0_sound d hd
private lemma sp_A_4_phi_1 : ∀ d ≤ 742, |(laneInt 80 sp_A_4_phip_1 sp_A_4_phim_1 d : ℝ) / 2 ^ 64 - gtc SG4.aR (1 / (2 * 512)) 1 ((d : ℝ) / 512)| ≤ ((147049839 : ℝ) / 2000000000000000000000) := fun d hd => by
  have hpbd0 := sp_A_4_pbd_0; simp only [Bool.and_eq_true] at hpbd0
  have hes1 := checkEserStream_of_forall 80 64 1 36893488147419103232 0 884279719003555 0 0 743 0 0 0 sp_A_4_phip_0 0 sp_A_4_phip_1 sp_A_4_phim_1 (fun k hk => by simpa using checkEserChk_sound 256 80 64 1 36893488147419103232 0 884279719003555 0 0 3 0 743 0 0 0 _ _ _ _ sp_A_4_eser_1 k (by omega) (by omega))
  have hm := mul_idx_scale_sound (by omega : 0 < 1) hes1 sp_A_4_al (u := fun k => gtc SG4.aR (1 / (2 * 512)) 0 ((k : ℝ) / 512)) (δu := ((203090561 : ℝ) / 100000000000000000000)) (Mu := (2 : ℝ) ^ 65 / 2 ^ 64 + ((203090561 : ℝ) / 100000000000000000000)) (fun k hk => by simpa [sp_A_4_phim_0] using sp_A_4_phi_0 k (by omega)) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hpbd0.1.1.1 hpbd0.1.1.2 (sp_A_4_phi_0 k (by omega))) (by positivity) (by positivity) d (by omega)
  rw [show gtc SG4.aR (1 / (2 * 512)) 1 ((d : ℝ) / 512) = ((0 + (d : ℤ) : ℤ) : ℝ) * (-2 * π * SG4.aR * (1 / (2 * 512)) / 512) * gtc SG4.aR (1 / (2 * 512)) 0 ((d : ℝ) / 512) / (1 : ℕ) by simp [gtc]; ring]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)]
  have hdR : (d : ℝ) ≤ 742 := by exact_mod_cast hd
  norm_num; linarith only [hdR]
private lemma sp_A_4_phi_2 : ∀ d ≤ 742, |(laneInt 80 sp_A_4_phip_2 sp_A_4_phim_2 d : ℝ) / 2 ^ 64 - gtc SG4.aR (1 / (2 * 512)) 2 ((d : ℝ) / 512)| ≤ ((133412793 : ℝ) / 100000000000000000000000) := fun d hd => by
  have hp0 := sp_A_4_pbd_0; have hp1 := sp_A_4_pbd_1; simp only [Bool.and_eq_true] at hp0 hp1
  have hes := checkEserStream_of_forall 80 64 2 36893488147419103232 0 884279719003555 0 442139859501778 743 0 sp_A_4_phip_0 sp_A_4_phim_0 sp_A_4_phip_1 sp_A_4_phim_1 sp_A_4_phip_2 sp_A_4_phim_2 (fun k hk => by simpa using checkEserChk_sound 256 80 64 2 36893488147419103232 0 884279719003555 0 442139859501778 3 0 743 0 _ _ _ _ _ _ sp_A_4_eser_2 k (by omega) (by omega))
  have hm := eser_step_sound (p := 0) hes sp_A_4_al sp_A_4_tb (base := fun k => Real.exp (-π * SG4.aR * ((k : ℝ) / 512) ^ 2)) (δ0 := ((203090561 : ℝ) / 100000000000000000000)) (δ1 := ((147049839 : ℝ) / 2000000000000000000000)) (M0 := (2 : ℝ) ^ 65 / 2 ^ 64 + ((203090561 : ℝ) / 100000000000000000000)) (M1 := (2 : ℝ) ^ 56 / 2 ^ 64 + ((147049839 : ℝ) / 2000000000000000000000)) (fun k hk => by rw [gtc_eq_base]; exact sp_A_4_phi_0 k (by omega)) (fun k hk => by rw [gtc_eq_base]; exact sp_A_4_phi_1 k (by omega)) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp0.1.1.1 hp0.1.1.2 (by rw [gtc_eq_base]; exact sp_A_4_phi_0 k (by omega))) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp1.1.1.1 hp1.1.1.2 (by rw [gtc_eq_base]; exact sp_A_4_phi_1 k (by omega))) (by positivity) (by positivity) (by positivity) (by positivity) d (by omega)
  rw [← gtc_eq_base SG4.aR 512 2 d]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)]
  have hdR : (d : ℝ) ≤ 742 := by exact_mod_cast hd
  norm_num; linarith only [hdR]
private lemma sp_A_4_phi_3 : ∀ d ≤ 742, |(laneInt 80 sp_A_4_phip_3 sp_A_4_phim_3 d : ℝ) / 2 ^ 64 - gtc SG4.aR (1 / (2 * 512)) 3 ((d : ℝ) / 512)| ≤ ((41159961 : ℝ) / 2500000000000000000000000) := fun d hd => by
  have hp0 := sp_A_4_pbd_1; have hp1 := sp_A_4_pbd_2; simp only [Bool.and_eq_true] at hp0 hp1
  have hes := checkEserStream_of_forall 80 64 3 55340232221128654848 0 884279719003555 0 442139859501778 743 0 sp_A_4_phip_1 sp_A_4_phim_1 sp_A_4_phip_2 sp_A_4_phim_2 sp_A_4_phip_3 sp_A_4_phim_3 (fun k hk => by simpa using checkEserChk_sound 256 80 64 3 55340232221128654848 0 884279719003555 0 442139859501778 3 0 743 0 _ _ _ _ _ _ sp_A_4_eser_3 k (by omega) (by omega))
  have hm := eser_step_sound (p := 1) hes sp_A_4_al sp_A_4_tb (base := fun k => Real.exp (-π * SG4.aR * ((k : ℝ) / 512) ^ 2)) (δ0 := ((147049839 : ℝ) / 2000000000000000000000)) (δ1 := ((133412793 : ℝ) / 100000000000000000000000)) (M0 := (2 : ℝ) ^ 56 / 2 ^ 64 + ((147049839 : ℝ) / 2000000000000000000000)) (M1 := (2 : ℝ) ^ 48 / 2 ^ 64 + ((133412793 : ℝ) / 100000000000000000000000)) (fun k hk => by rw [gtc_eq_base]; exact sp_A_4_phi_1 k (by omega)) (fun k hk => by rw [gtc_eq_base]; exact sp_A_4_phi_2 k (by omega)) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp0.1.1.1 hp0.1.1.2 (by rw [gtc_eq_base]; exact sp_A_4_phi_1 k (by omega))) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp1.1.1.1 hp1.1.1.2 (by rw [gtc_eq_base]; exact sp_A_4_phi_2 k (by omega))) (by positivity) (by positivity) (by positivity) (by positivity) d (by omega)
  rw [← gtc_eq_base SG4.aR 512 3 d]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)]
  have hdR : (d : ℝ) ≤ 742 := by exact_mod_cast hd
  norm_num; linarith only [hdR]
private lemma sp_A_4_phi_4 : ∀ d ≤ 742, |(laneInt 80 sp_A_4_phip_4 sp_A_4_phim_4 d : ℝ) / 2 ^ 64 - gtc SG4.aR (1 / (2 * 512)) 4 ((d : ℝ) / 512)| ≤ ((39012507 : ℝ) / 200000000000000000000000000) := fun d hd => by
  have hp0 := sp_A_4_pbd_2; have hp1 := sp_A_4_pbd_3; simp only [Bool.and_eq_true] at hp0 hp1
  have hes := checkEserStream_of_forall 80 64 4 55340232221128654848 0 884279719003555 0 442139859501778 743 0 sp_A_4_phip_2 sp_A_4_phim_2 sp_A_4_phip_3 sp_A_4_phim_3 sp_A_4_phip_4 sp_A_4_phim_4 (fun k hk => by simpa using checkEserChk_sound 256 80 64 4 55340232221128654848 0 884279719003555 0 442139859501778 3 0 743 0 _ _ _ _ _ _ sp_A_4_eser_4 k (by omega) (by omega))
  have hm := eser_step_sound (p := 2) hes sp_A_4_al sp_A_4_tb (base := fun k => Real.exp (-π * SG4.aR * ((k : ℝ) / 512) ^ 2)) (δ0 := ((133412793 : ℝ) / 100000000000000000000000)) (δ1 := ((41159961 : ℝ) / 2500000000000000000000000)) (M0 := (2 : ℝ) ^ 48 / 2 ^ 64 + ((133412793 : ℝ) / 100000000000000000000000)) (M1 := (2 : ℝ) ^ 39 / 2 ^ 64 + ((41159961 : ℝ) / 2500000000000000000000000)) (fun k hk => by rw [gtc_eq_base]; exact sp_A_4_phi_2 k (by omega)) (fun k hk => by rw [gtc_eq_base]; exact sp_A_4_phi_3 k (by omega)) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp0.1.1.1 hp0.1.1.2 (by rw [gtc_eq_base]; exact sp_A_4_phi_2 k (by omega))) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp1.1.1.1 hp1.1.1.2 (by rw [gtc_eq_base]; exact sp_A_4_phi_3 k (by omega))) (by positivity) (by positivity) (by positivity) (by positivity) d (by omega)
  rw [← gtc_eq_base SG4.aR 512 4 d]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)]
  have hdR : (d : ℝ) ≤ 742 := by exact_mod_cast hd
  norm_num; linarith only [hdR]
private lemma sp_A_4_phi_5 : ∀ d ≤ 742, |(laneInt 80 sp_A_4_phip_5 sp_A_4_phim_5 d : ℝ) / 2 ^ 64 - gtc SG4.aR (1 / (2 * 512)) 5 ((d : ℝ) / 512)| ≤ ((112086683 : ℝ) / 2500000000000000000000000000) := fun d hd => by
  have hp0 := sp_A_4_pbd_3; have hp1 := sp_A_4_pbd_4; simp only [Bool.and_eq_true] at hp0 hp1
  have hes := checkEserStream_of_forall 80 64 5 73786976294838206464 0 884279719003555 0 442139859501778 743 0 sp_A_4_phip_3 sp_A_4_phim_3 sp_A_4_phip_4 sp_A_4_phim_4 sp_A_4_phip_5 sp_A_4_phim_5 (fun k hk => by simpa using checkEserChk_sound 256 80 64 5 73786976294838206464 0 884279719003555 0 442139859501778 3 0 743 0 _ _ _ _ _ _ sp_A_4_eser_5 k (by omega) (by omega))
  have hm := eser_step_sound (p := 3) hes sp_A_4_al sp_A_4_tb (base := fun k => Real.exp (-π * SG4.aR * ((k : ℝ) / 512) ^ 2)) (δ0 := ((41159961 : ℝ) / 2500000000000000000000000)) (δ1 := ((39012507 : ℝ) / 200000000000000000000000000)) (M0 := (2 : ℝ) ^ 39 / 2 ^ 64 + ((41159961 : ℝ) / 2500000000000000000000000)) (M1 := (2 : ℝ) ^ 31 / 2 ^ 64 + ((39012507 : ℝ) / 200000000000000000000000000)) (fun k hk => by rw [gtc_eq_base]; exact sp_A_4_phi_3 k (by omega)) (fun k hk => by rw [gtc_eq_base]; exact sp_A_4_phi_4 k (by omega)) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp0.1.1.1 hp0.1.1.2 (by rw [gtc_eq_base]; exact sp_A_4_phi_3 k (by omega))) (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hp1.1.1.1 hp1.1.1.2 (by rw [gtc_eq_base]; exact sp_A_4_phi_4 k (by omega))) (by positivity) (by positivity) (by positivity) (by positivity) d (by omega)
  rw [← gtc_eq_base SG4.aR 512 5 d]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)]
  have hdR : (d : ℝ) ≤ 742 := by exact_mod_cast hd
  norm_num; linarith only [hdR]
private lemma sp_A_4_Bp_0_sound {j : ℕ} (hj1 : 282 ≤ j) (hj2 : j < 8192) :
    |(laneInt 80 sp_A_4_Bp_0 sp_A_4_Bm_0 (j - 282) : ℝ) / 2 ^ 64 - ∑ k ∈ range SG4.len, SG4.cR k * ((if ((((j : ℕ) : ℤ) - ((k * 128 : ℕ) : ℤ)).natAbs) ≤ 742 then gtc SG4.aR (1 / (2 * 512)) 0 (((((j : ℕ) : ℤ) - ((k * 128 : ℕ) : ℤ) : ℤ) : ℝ) / 512) else 0) + (if j + k * 128 ≤ 742 then gtc SG4.aR (1 / (2 * 512)) 0 (((j + k * 128 : ℕ) : ℝ) / 512) else 0))| ≤ ((54244309 : ℝ) / 100000000000000000) := by
  have hpbd := sp_A_4_pbd_0; simp only [Bool.and_eq_true] at hpbd
  have hjt : 282 + (j - 282) = j := by omega
  have hc := spatial_conv_sym_sound (G := SG4) (Q := 512) (stride := 128) (mOff := 384) (mirCnt := 4) (nSub := 70) (D := 742) (j0 := 282) (lenOut := 7910) (B := 65) (tol := 36893488147419103232) (cs := 256) (chunks := 31) (p := 0) (by omega) (by omega) (by omega) (by norm_num) (by omega) (by dsimp [SG4]; omega) (by norm_num) (by norm_num) (by norm_num) (fun k _ => by have := cb_lane (by omega) (by norm_num) g4_cp_bd k; rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun k _ => by have := cb_lane (by omega) (by norm_num) g4_cm_bd k; rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.1 d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.2 d) (Nat.pow_le_pow_right (by omega) (by omega))) SG4_l1 (by positivity) sp_A_4_phi_0 (fun k hk t ht hle => by dsimp [SG4] at hk; omega) (fun k hk t ht hle => by dsimp [SG4] at hk; omega) sp_A_4_conv_0 (j - 282) (by omega)
  rw [hjt] at hc; exact hc.trans (by push_cast; norm_num)
private lemma sp_A_4_Bp_1_sound {j : ℕ} (hj1 : 282 ≤ j) (hj2 : j < 8192) :
    |(laneInt 80 sp_A_4_Bp_1 sp_A_4_Bm_1 (j - 282) : ℝ) / 2 ^ 64 - ∑ k ∈ range SG4.len, SG4.cR k * ((if ((((j : ℕ) : ℤ) - ((k * 128 : ℕ) : ℤ)).natAbs) ≤ 742 then gtc SG4.aR (1 / (2 * 512)) 1 (((((j : ℕ) : ℤ) - ((k * 128 : ℕ) : ℤ) : ℤ) : ℝ) / 512) else 0) + (if j + k * 128 ≤ 742 then gtc SG4.aR (1 / (2 * 512)) 1 (((j + k * 128 : ℕ) : ℝ) / 512) else 0))| ≤ ((19638079 : ℝ) / 1000000000000000000) := by
  have hpbd := sp_A_4_pbd_1; simp only [Bool.and_eq_true] at hpbd
  have hjt : 282 + (j - 282) = j := by omega
  have hc := spatial_conv_sym_sound (G := SG4) (Q := 512) (stride := 128) (mOff := 384) (mirCnt := 4) (nSub := 70) (D := 742) (j0 := 282) (lenOut := 7910) (B := 65) (tol := 36893488147419103232) (cs := 256) (chunks := 31) (p := 1) (by omega) (by omega) (by omega) (by norm_num) (by omega) (by dsimp [SG4]; omega) (by norm_num) (by norm_num) (by norm_num) (fun k _ => by have := cb_lane (by omega) (by norm_num) g4_cp_bd k; rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun k _ => by have := cb_lane (by omega) (by norm_num) g4_cm_bd k; rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.1 d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.2 d) (Nat.pow_le_pow_right (by omega) (by omega))) SG4_l1 (by positivity) sp_A_4_phi_1 (fun k hk t ht hle => by dsimp [SG4] at hk; omega) (fun k hk t ht hle => by dsimp [SG4] at hk; omega) sp_A_4_conv_1 (j - 282) (by omega)
  rw [hjt] at hc; exact hc.trans (by push_cast; norm_num)
private lemma sp_A_4_Bp_2_sound {j : ℕ} (hj1 : 282 ≤ j) (hj2 : j < 8192) :
    |(laneInt 80 sp_A_4_Bp_2 sp_A_4_Bm_2 (j - 282) : ℝ) / 2 ^ 64 - ∑ k ∈ range SG4.len, SG4.cR k * ((if ((((j : ℕ) : ℤ) - ((k * 128 : ℕ) : ℤ)).natAbs) ≤ 742 then gtc SG4.aR (1 / (2 * 512)) 2 (((((j : ℕ) : ℤ) - ((k * 128 : ℕ) : ℤ) : ℤ) : ℝ) / 512) else 0) + (if j + k * 128 ≤ 742 then gtc SG4.aR (1 / (2 * 512)) 2 (((j + k * 128 : ℕ) : ℝ) / 512) else 0))| ≤ ((44542241 : ℝ) / 125000000000000000000) := by
  have hpbd := sp_A_4_pbd_2; simp only [Bool.and_eq_true] at hpbd
  have hjt : 282 + (j - 282) = j := by omega
  have hc := spatial_conv_sym_sound (G := SG4) (Q := 512) (stride := 128) (mOff := 384) (mirCnt := 4) (nSub := 70) (D := 742) (j0 := 282) (lenOut := 7910) (B := 65) (tol := 36893488147419103232) (cs := 256) (chunks := 31) (p := 2) (by omega) (by omega) (by omega) (by norm_num) (by omega) (by dsimp [SG4]; omega) (by norm_num) (by norm_num) (by norm_num) (fun k _ => by have := cb_lane (by omega) (by norm_num) g4_cp_bd k; rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun k _ => by have := cb_lane (by omega) (by norm_num) g4_cm_bd k; rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.1 d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.2 d) (Nat.pow_le_pow_right (by omega) (by omega))) SG4_l1 (by positivity) sp_A_4_phi_2 (fun k hk t ht hle => by dsimp [SG4] at hk; omega) (fun k hk t ht hle => by dsimp [SG4] at hk; omega) sp_A_4_conv_2 (j - 282) (by omega)
  rw [hjt] at hc; exact hc.trans (by push_cast; norm_num)
private lemma sp_A_4_Bp_3_sound {j : ℕ} (hj1 : 282 ≤ j) (hj2 : j < 8192) :
    |(laneInt 80 sp_A_4_Bp_3 sp_A_4_Bm_3 (j - 282) : ℝ) / 2 ^ 64 - ∑ k ∈ range SG4.len, SG4.cR k * ((if ((((j : ℕ) : ℤ) - ((k * 128 : ℕ) : ℤ)).natAbs) ≤ 742 then gtc SG4.aR (1 / (2 * 512)) 3 (((((j : ℕ) : ℤ) - ((k * 128 : ℕ) : ℤ) : ℤ) : ℝ) / 512) else 0) + (if j + k * 128 ≤ 742 then gtc SG4.aR (1 / (2 * 512)) 3 (((j + k * 128 : ℕ) : ℝ) / 512) else 0))| ≤ ((439754301 : ℝ) / 100000000000000000000000) := by
  have hpbd := sp_A_4_pbd_3; simp only [Bool.and_eq_true] at hpbd
  have hjt : 282 + (j - 282) = j := by omega
  have hc := spatial_conv_sym_sound (G := SG4) (Q := 512) (stride := 128) (mOff := 384) (mirCnt := 4) (nSub := 70) (D := 742) (j0 := 282) (lenOut := 7910) (B := 65) (tol := 36893488147419103232) (cs := 256) (chunks := 31) (p := 3) (by omega) (by omega) (by omega) (by norm_num) (by omega) (by dsimp [SG4]; omega) (by norm_num) (by norm_num) (by norm_num) (fun k _ => by have := cb_lane (by omega) (by norm_num) g4_cp_bd k; rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun k _ => by have := cb_lane (by omega) (by norm_num) g4_cm_bd k; rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.1 d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.2 d) (Nat.pow_le_pow_right (by omega) (by omega))) SG4_l1 (by positivity) sp_A_4_phi_3 (fun k hk t ht hle => by dsimp [SG4] at hk; omega) (fun k hk t ht hle => by dsimp [SG4] at hk; omega) sp_A_4_conv_3 (j - 282) (by omega)
  rw [hjt] at hc; exact hc.trans (by push_cast; norm_num)
private lemma sp_A_4_Bp_4_sound {j : ℕ} (hj1 : 282 ≤ j) (hj2 : j < 8192) :
    |(laneInt 80 sp_A_4_Bp_4 sp_A_4_Bm_4 (j - 282) : ℝ) / 2 ^ 64 - ∑ k ∈ range SG4.len, SG4.cR k * ((if ((((j : ℕ) : ℤ) - ((k * 128 : ℕ) : ℤ)).natAbs) ≤ 742 then gtc SG4.aR (1 / (2 * 512)) 4 (((((j : ℕ) : ℤ) - ((k * 128 : ℕ) : ℤ) : ℤ) : ℝ) / 512) else 0) + (if j + k * 128 ≤ 742 then gtc SG4.aR (1 / (2 * 512)) 4 (((j + k * 128 : ℕ) : ℝ) / 512) else 0))| ≤ ((522084901 : ℝ) / 10000000000000000000000000) := by
  have hpbd := sp_A_4_pbd_4; simp only [Bool.and_eq_true] at hpbd
  have hjt : 282 + (j - 282) = j := by omega
  have hc := spatial_conv_sym_sound (G := SG4) (Q := 512) (stride := 128) (mOff := 384) (mirCnt := 4) (nSub := 70) (D := 742) (j0 := 282) (lenOut := 7910) (B := 65) (tol := 36893488147419103232) (cs := 256) (chunks := 31) (p := 4) (by omega) (by omega) (by omega) (by norm_num) (by omega) (by dsimp [SG4]; omega) (by norm_num) (by norm_num) (by norm_num) (fun k _ => by have := cb_lane (by omega) (by norm_num) g4_cp_bd k; rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun k _ => by have := cb_lane (by omega) (by norm_num) g4_cm_bd k; rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.1 d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.2 d) (Nat.pow_le_pow_right (by omega) (by omega))) SG4_l1 (by positivity) sp_A_4_phi_4 (fun k hk t ht hle => by dsimp [SG4] at hk; omega) (fun k hk t ht hle => by dsimp [SG4] at hk; omega) sp_A_4_conv_4 (j - 282) (by omega)
  rw [hjt] at hc; exact hc.trans (by push_cast; norm_num)
private lemma sp_A_4_Bp_5_sound {j : ℕ} (hj1 : 282 ≤ j) (hj2 : j < 8192) :
    |(laneInt 80 sp_A_4_Bp_5 sp_A_4_Bm_5 (j - 282) : ℝ) / 2 ^ 64 - ∑ k ∈ range SG4.len, SG4.cR k * ((if ((((j : ℕ) : ℤ) - ((k * 128 : ℕ) : ℤ)).natAbs) ≤ 742 then gtc SG4.aR (1 / (2 * 512)) 5 (((((j : ℕ) : ℤ) - ((k * 128 : ℕ) : ℤ) : ℤ) : ℝ) / 512) else 0) + (if j + k * 128 ≤ 742 then gtc SG4.aR (1 / (2 * 512)) 5 (((j + k * 128 : ℕ) : ℝ) / 512) else 0))| ≤ ((12083501 : ℝ) / 1000000000000000000000000) := by
  have hpbd := sp_A_4_pbd_5; simp only [Bool.and_eq_true] at hpbd
  have hjt : 282 + (j - 282) = j := by omega
  have hc := spatial_conv_sym_sound (G := SG4) (Q := 512) (stride := 128) (mOff := 384) (mirCnt := 4) (nSub := 70) (D := 742) (j0 := 282) (lenOut := 7910) (B := 65) (tol := 36893488147419103232) (cs := 256) (chunks := 31) (p := 5) (by omega) (by omega) (by omega) (by norm_num) (by omega) (by dsimp [SG4]; omega) (by norm_num) (by norm_num) (by norm_num) (fun k _ => by have := cb_lane (by omega) (by norm_num) g4_cp_bd k; rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun k _ => by have := cb_lane (by omega) (by norm_num) g4_cm_bd k; rw [Nat.shiftLeft_eq]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by norm_num)) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.1 d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hpbd.1.1.2 d) (Nat.pow_le_pow_right (by omega) (by omega))) SG4_l1 (by positivity) sp_A_4_phi_5 (fun k hk t ht hle => by dsimp [SG4] at hk; omega) (fun k hk t ht hle => by dsimp [SG4] at hk; omega) sp_A_4_conv_5 (j - 282) (by omega)
  rw [hjt] at hc; exact hc.trans (by push_cast; norm_num)
theorem sp_A_4_sound {j : ℕ} (hj1 : 282 ≤ j) (hj2 : j < 8192) {u : ℝ} (hu : |u| ≤ 1) :
    |SG4.spatial ((j : ℝ) / 512 + u / (2 * 512)) -
      ∑ p ∈ range (5 + 1), (laneInt 80 (sp_A_4_BpFn p) (sp_A_4_BmFn p) (j - 282) : ℝ) / 2 ^ 64 * u ^ p| ≤ ((1438960357 : ℝ) / 500000000000000000) := by
  have hBp_all : ∀ p ≤ 5, |(laneInt 80 (sp_A_4_BpFn p) (sp_A_4_BmFn p) (j - 282) : ℝ) / 2 ^ 64 - ∑ k ∈ range SG4.len, SG4.cR k * ((if ((((j : ℕ) : ℤ) - ((k * 128 : ℕ) : ℤ)).natAbs) ≤ 742 then gtc SG4.aR (1 / (2 * 512)) p (((((j : ℕ) : ℤ) - ((k * 128 : ℕ) : ℤ) : ℤ) : ℝ) / 512) else 0) + (if j + k * 128 ≤ 742 then gtc SG4.aR (1 / (2 * 512)) p (((j + k * 128 : ℕ) : ℝ) / 512) else 0))| ≤ (fun p => match p with | 0 => (((54244309 : ℝ) / 100000000000000000)) | 1 => (((19638079 : ℝ) / 1000000000000000000)) | 2 => (((44542241 : ℝ) / 125000000000000000000)) | 3 => (((439754301 : ℝ) / 100000000000000000000000)) | 4 => (((522084901 : ℝ) / 10000000000000000000000000)) | 5 => (((12083501 : ℝ) / 1000000000000000000000000)) | _ => 0) p := by
    intro p hp; match p with
    | 0 => exact sp_A_4_Bp_0_sound hj1 hj2
    | 1 => exact sp_A_4_Bp_1_sound hj1 hj2
    | 2 => exact sp_A_4_Bp_2_sound hj1 hj2
    | 3 => exact sp_A_4_Bp_3_sound hj1 hj2
    | 4 => exact sp_A_4_Bp_4_sound hj1 hj2
    | 5 => exact sp_A_4_Bp_5_sound hj1 hj2
    | _ + 6 => omega
  have hpi := pi_bounds
  have hgt := group_spatial_taylor (G := SG4) (Q := 512) (stride := 128) (D := 742) (m := 5) (η := 1 / (2 * 512)) (A := ((355969 : ℝ) / 10000000)) (B := ((7491 : ℝ) / 625000000)) rfl (by omega) (by omega) (by norm_num [SG4]) (by positivity) (by norm_num) (by simp only [SG4, SGroup.aR]; push_cast; linarith only [hpi.2]) (by simp only [SG4, SGroup.aR]; push_cast; linarith only [hpi.2]) SG4_l1 hBp_all hu
  have hec : ecoef ((355969 : ℝ) / 10000000) ((7491 : ℝ) / 625000000) (5 + 1) ≤ ((9183617 : ℝ) / 2500000000000000000) := by
    simpa using ecoef_le_of_rat ((355969 : ℚ) / 10000000) ((7491 : ℚ) / 625000000) ((9183617 : ℚ) / 2500000000000000000) (5 + 1) (by decide +kernel)
  have ht := exp_pi_le (by omega : 0 < 262144) (by positivity : 0 < 10000000000000000) c_sp_A_4_tail
  have ht' : Real.exp (-π * SG4.aR * ((742 + 1 : ℝ) / 512 - 1 / (2 * 512)) ^ 2) ≤ ((49957 : ℝ) / 10000000000000000) := by
    push_cast at ht
    rw [show -π * SG4.aR * ((742 + 1 : ℝ) / 512 - 1 / (2 * 512)) ^ 2 = π * ((((-2205225) : ℝ) / 262144)) by simp [SG4, SGroup.aR]; ring]
    exact ht
  rw [show u / (2 * (512 : ℝ)) = 1 / (2 * 512) * u by ring]
  refine hgt.trans ?_
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  push_cast; linarith only [hec, ht']

end SignUnc.Swar
