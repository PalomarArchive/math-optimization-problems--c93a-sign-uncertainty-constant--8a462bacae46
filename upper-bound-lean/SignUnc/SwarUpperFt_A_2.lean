module

public import SignUnc.SwarUpperBase
public import SUCert.SwarEnv_A_4
public import SUCert.SwarFt_A_4_0
public import SUCert.SwarFt_A_4_1
public import SUCert.SwarEnv_A_5
public import SUCert.SwarFt_A_5_0
public import SUCert.SwarFt_A_5_1
import SignUnc.SwarUpperFt_B_0

@[expose] public section

namespace SignUnc.Swar

open Finset BigOperators Real Complex SignUnc SignUnc.Chk Ival.Ball

private lemma env_eq_base (a QR : ℝ) (j0 k j q : ℕ) (hjt : j0 + k = j) :
    2 / Real.sqrt a * Real.exp (-π * (1 / a) * ((j : ℝ) / QR) ^ 2) *
      ecoef (-2 * π * (1 / a) * ((j : ℝ) / QR) * (1 / (2 * QR))) (-π * (1 / a) * (1 / (2 * QR)) ^ 2) q =
    2 / Real.sqrt a * Real.exp (-π * (1 / a) * (((j0 + k : ℤ) : ℝ) / QR) ^ 2) *
      ecoef (((j0 + k : ℤ) : ℝ) * (-2 * π * (1 / a) * (1 / (2 * QR)) / QR)) (-π * (1 / a) * (1 / (2 * QR)) ^ 2) q := by
  have hjR : (j : ℝ) = ((j0 + k : ℤ) : ℝ) := by exact_mod_cast hjt.symm
  rw [hjR]; refine congrArg _ (congrArg (fun x => ecoef x _ _) ?_); ring

noncomputable def ev_A_4_EpFn : ℕ → ℕ | 0 => ev_A_4_Ep_0 | 1 => ev_A_4_Ep_1 | 2 => ev_A_4_Ep_2 | 3 => ev_A_4_Ep_3 | 4 => ev_A_4_Ep_4 | _ => 0
noncomputable def ev_A_4_EmFn : ℕ → ℕ | 0 => ev_A_4_Em_0 | 1 => ev_A_4_Em_1 | 2 => ev_A_4_Em_2 | 3 => ev_A_4_Em_3 | 4 => ev_A_4_Em_4 | _ => 0
noncomputable def ft_A_4_TpFn : ℕ → ℕ | 0 => ft_A_4_Tp_0 | 1 => ft_A_4_Tp_1 | 2 => ft_A_4_Tp_2 | 3 => ft_A_4_Tp_3 | 4 => ft_A_4_Tp_4 | 5 => ft_A_4_Tp_5 | 6 => ft_A_4_Tp_6 | 7 => ft_A_4_Tp_7 | 8 => ft_A_4_Tp_8 | 9 => ft_A_4_Tp_9 | 10 => ft_A_4_Tp_10 | 11 => ft_A_4_Tp_11 | 12 => ft_A_4_Tp_12 | 13 => ft_A_4_Tp_13 | 14 => ft_A_4_Tp_14 | _ => 0
noncomputable def ft_A_4_TmFn : ℕ → ℕ | 0 => ft_A_4_Tm_0 | 1 => ft_A_4_Tm_1 | 2 => ft_A_4_Tm_2 | 3 => ft_A_4_Tm_3 | 4 => ft_A_4_Tm_4 | 5 => ft_A_4_Tm_5 | 6 => ft_A_4_Tm_6 | 7 => ft_A_4_Tm_7 | 8 => ft_A_4_Tm_8 | 9 => ft_A_4_Tm_9 | 10 => ft_A_4_Tm_10 | 11 => ft_A_4_Tm_11 | 12 => ft_A_4_Tm_12 | 13 => ft_A_4_Tm_13 | 14 => ft_A_4_Tm_14 | _ => 0
private lemma ev_A_4_E_0 : ∀ k < 2790, |(laneInt 80 ev_A_4_Ep_0 ev_A_4_Em_0 k : ℝ) / 2 ^ 64 - 2 / Real.sqrt SG4.aR * Real.exp (-π * (1 / SG4.aR) * (((282 + k : ℤ) : ℝ) / 512) ^ 2) * ecoef ((((282 + k : ℤ) : ℝ)) * (-2 * π * (1 / SG4.aR) * (1 / (2 * 512)) / 512)) (-π * (1 / SG4.aR) * (1 / (2 * 512)) ^ 2) 0| ≤ ((286790063 : ℝ) / 10000000000000000000) := by
  have hrec := ev_A_4_rec; simp only [Bool.and_eq_true, beq_iff_eq] at hrec
  rcases hrec with ⟨⟨⟨⟨he0e, hd0e⟩, hdchk⟩, hechk⟩, hscchk⟩
  have he0 := exp_pi_near (by omega : 0 < 262144) c_ev_A_4_e0
  have hd0 := exp_pi_near (by omega : 0 < 1048576) c_ev_A_4_d0
  have hw := exp_pi_near (by omega : 0 < 524288) c_ev_A_4_w
  have hdw := checkScaleConstW_of_forall 80 80 18446633539075844480 0 64 36893488147419103232 2789 _ 0 _ 0 (fun k hk => by simpa using checkScaleConstChk_sound 256 80 80 18446633539075844480 0 64 36893488147419103232 11 0 2789 _ 0 _ 0 hdchk k (by omega) (by omega))
  have hew := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 2789 _ 0 _ 0 _ 0 (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 11 0 2789 _ 0 _ 0 _ 0 hechk k (by omega) (by omega))
  have hsc := checkScaleConstW_of_forall 80 80 18446744073709551616 0 64 36893488147419103232 2790 _ 0 _ 0 (fun k hk => by simpa using checkScaleConstChk_sound 256 80 80 18446744073709551616 0 64 36893488147419103232 11 0 2790 _ 0 _ 0 hscchk k (by omega) (by omega))
  have her := exp_rec_cert_sound (W := 80) (P := 64) (N := 2789) (tol := 36893488147419103232) (c := 1 / SG4.aR) (y0 := 282 / 512) (Δ := 1 / 512) (e0 := 16 / 2 ^ 64) (ew := 16 / 2 ^ 64) (by norm_num [SG4, SGroup.aR]) (by norm_num) (by norm_num) (by positivity) (by positivity) (by rw [he0e]; convert he0 using 3; simp [SG4, SGroup.aR]; ring) (by rw [hd0e]; convert hd0 using 3; simp [SG4, SGroup.aR]; ring) (by convert hw using 3; simp [SG4, SGroup.aR]; ring) hdw hew (by norm_num) (by norm_num)
  have hisq := isq_4_near
  have ha0 : 0 < SG4.aR := by norm_num [SG4, SGroup.aR]
  have hMc : |2 / Real.sqrt SG4.aR| ≤ (18446744073709551616 + 1 : ℝ) / 2 ^ 64 := by rw [abs_of_pos (by positivity)]; linarith only [(abs_le.mp hisq).1]
  have hss := scale_const_stream_sound hsc (by simpa using hisq) hMc (x := fun k => Real.exp (-π * (1 / SG4.aR) * ((282 : ℝ) / 512 + k * (1 / 512)) ^ 2)) (δx := 16 / 2 ^ 64 + (2789 : ℝ) * (2 * (16 / 2 ^ 64 + (2789 : ℝ) * (2 * (16 / 2 ^ 64) + (36893488147419103232 : ℝ) / 2 ^ 128)) + (36893488147419103232 : ℝ) / 2 ^ 128)) (fun k hk => by have h := her k (by omega); simp only [laneInt, lane_zero, Nat.cast_zero, sub_zero] at h ⊢; exact h.trans (by (have hkR : (k : ℝ) ≤ 2789 := by exact_mod_cast (by omega : k ≤ 2789)); push_cast; linarith only [hkR])) (by positivity) (by positivity)
  intro k hk; have hs := hss k hk; simp only [ev_A_4_Em_0, laneInt, lane_zero, Nat.cast_zero, sub_zero] at hs ⊢
  have hex1 : |Real.exp (-π * (1 / SG4.aR) * ((282 : ℝ) / 512 + k * (1 / 512)) ^ 2)| ≤ 1 := by rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.mpr (by rw [show -π * (1 / SG4.aR) * ((282 : ℝ) / 512 + k * (1 / 512)) ^ 2 = -(π * (1 / SG4.aR) * ((282 : ℝ) / 512 + k * (1 / 512)) ^ 2) by ring]; exact neg_nonpos.mpr (by positivity))
  simp only [ecoef_zero, mul_one, Int.cast_add, Int.cast_natCast, Int.cast_ofNat, show ((282 : ℝ) + k) / 512 = (282 : ℝ) / 512 + k * (1 / 512) by ring]
  exact hs.trans (by push_cast; linarith only [hex1])
private lemma ev_A_4_al : |(((0 : ℤ) - 55267482437722 : ℤ) : ℝ) / 2 ^ 64 - (-2 * π * (1 / SG4.aR) * (1 / (2 * 512)) / 512)| ≤ 16 / 2 ^ 64 := by have h := pi_mul_near (by omega : 0 < 1048576) c_ev_A_4_al; convert h using 2; simp [SG4, SGroup.aR]; ring
private lemma ev_A_4_tb : |(((0 : ℤ) - 27633741218861 : ℤ) : ℝ) / 2 ^ 64 - 2 * (-π * (1 / SG4.aR) * (1 / (2 * 512)) ^ 2)| ≤ 16 / 2 ^ 64 := by have h := pi_mul_near (by omega : 0 < 2097152) c_ev_A_4_tb; convert h using 2; simp [SG4, SGroup.aR]; ring
private lemma ev_A_4_E_1 : ∀ k < 2790, |(laneInt 80 ev_A_4_Ep_1 ev_A_4_Em_1 k : ℝ) / 2 ^ 64 - 2 / Real.sqrt SG4.aR * Real.exp (-π * (1 / SG4.aR) * (((282 + k : ℤ) : ℝ) / 512) ^ 2) * ecoef ((((282 + k : ℤ) : ℝ)) * (-2 * π * (1 / SG4.aR) * (1 / (2 * 512)) / 512)) (-π * (1 / SG4.aR) * (1 / (2 * 512)) ^ 2) 1| ≤ ((266536121 : ℝ) / 1000000000000000000000) := fun k hk => by
  have hb0 := ev_A_4_bd_0; simp only [Bool.and_eq_true] at hb0
  have hchk := checkEserStream_of_forall 80 64 1 36893488147419103232 0 55267482437722 0 0 2790 282 0 0 ev_A_4_Ep_0 0 ev_A_4_Ep_1 ev_A_4_Em_1 (fun r hr => by simpa using checkEserChk_sound 256 80 64 1 36893488147419103232 0 55267482437722 0 0 11 0 2790 282 0 0 _ _ _ _ ev_A_4_eser_1 r (by omega) (by omega))
  have hm := mul_idx_scale_sound (by omega : 0 < 1) hchk ev_A_4_al (u := fun r => 2 / Real.sqrt SG4.aR * Real.exp (-π * (1 / SG4.aR) * (((282 + r : ℤ) : ℝ) / 512) ^ 2)) (δu := ((286790063 : ℝ) / 10000000000000000000)) (Mu := (2 : ℝ) ^ 64 / 2 ^ 64 + ((286790063 : ℝ) / 10000000000000000000)) (fun r hr => by simpa [ev_A_4_Em_0, ecoef_zero] using ev_A_4_E_0 r hr) (fun r hr => abs_exact_le_of_cb (by omega) (by norm_num) hb0.1 hb0.2 (by simpa [ecoef_zero] using ev_A_4_E_0 r hr)) (by positivity) (by positivity) k hk
  rw [show 2 / Real.sqrt SG4.aR * Real.exp (-π * (1 / SG4.aR) * (((282 + k : ℤ) : ℝ) / 512) ^ 2) * ecoef ((((282 + k : ℤ) : ℝ)) * (-2 * π * (1 / SG4.aR) * (1 / (2 * 512)) / 512)) (-π * (1 / SG4.aR) * (1 / (2 * 512)) ^ 2) 1 = (((282 + k : ℤ) : ℝ)) * (-2 * π * (1 / SG4.aR) * (1 / (2 * 512)) / 512) * (2 / Real.sqrt SG4.aR * Real.exp (-π * (1 / SG4.aR) * (((282 + k : ℤ) : ℝ) / 512) ^ 2)) / (1 : ℕ) by simp [ecoef]; ring]
  refine hm.trans ?_
  have hkR : (k : ℝ) ≤ 2789 := by exact_mod_cast (by omega : k ≤ 2789)
  simp only [Int.cast_add, Int.cast_ofNat, Int.cast_natCast, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (282 : ℝ) + k)]
  norm_num; linarith only [hkR]
private lemma ev_A_4_E_2 : ∀ k < 2790, |(laneInt 80 ev_A_4_Ep_2 ev_A_4_Em_2 k : ℝ) / 2 ^ 64 - 2 / Real.sqrt SG4.aR * Real.exp (-π * (1 / SG4.aR) * (((282 + k : ℤ) : ℝ) / 512) ^ 2) * ecoef ((((282 + k : ℤ) : ℝ)) * (-2 * π * (1 / SG4.aR) * (1 / (2 * 512)) / 512)) (-π * (1 / SG4.aR) * (1 / (2 * 512)) ^ 2) 2| ≤ ((122017 : ℝ) / 97656250000000000000) := fun k hk => by
  have hb0 := ev_A_4_bd_0; have hb1 := ev_A_4_bd_1; simp only [Bool.and_eq_true] at hb0 hb1
  have hchk := checkEserStream_of_forall 80 64 2 36893488147419103232 0 55267482437722 0 27633741218861 2790 282 ev_A_4_Ep_0 ev_A_4_Em_0 ev_A_4_Ep_1 ev_A_4_Em_1 ev_A_4_Ep_2 ev_A_4_Em_2 (fun r hr => by simpa using checkEserChk_sound 256 80 64 2 36893488147419103232 0 55267482437722 0 27633741218861 11 0 2790 282 _ _ _ _ _ _ ev_A_4_eser_2 r (by omega) (by omega))
  have hm := eser_step_sound (p := 0) hchk ev_A_4_al ev_A_4_tb (base := fun r => 2 / Real.sqrt SG4.aR * Real.exp (-π * (1 / SG4.aR) * (((282 + r : ℤ) : ℝ) / 512) ^ 2)) (δ0 := ((286790063 : ℝ) / 10000000000000000000)) (δ1 := ((266536121 : ℝ) / 1000000000000000000000)) (M0 := (2 : ℝ) ^ 64 / 2 ^ 64 + ((286790063 : ℝ) / 10000000000000000000)) (M1 := (2 : ℝ) ^ 54 / 2 ^ 64 + ((266536121 : ℝ) / 1000000000000000000000)) ev_A_4_E_0 ev_A_4_E_1 (fun r hr => abs_exact_le_of_cb (by omega) (by norm_num) hb0.1 hb0.2 (ev_A_4_E_0 r hr)) (fun r hr => abs_exact_le_of_cb (by omega) (by norm_num) hb1.1 hb1.2 (ev_A_4_E_1 r hr)) (by positivity) (by positivity) (by positivity) (by positivity) k hk
  refine hm.trans ?_
  have hkR : (k : ℝ) ≤ 2789 := by exact_mod_cast (by omega : k ≤ 2789)
  simp only [Int.cast_add, Int.cast_ofNat, Int.cast_natCast, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (282 : ℝ) + k)]
  norm_num; linarith only [hkR]
private lemma ev_A_4_E_3 : ∀ k < 2790, |(laneInt 80 ev_A_4_Ep_3 ev_A_4_Em_3 k : ℝ) / 2 ^ 64 - 2 / Real.sqrt SG4.aR * Real.exp (-π * (1 / SG4.aR) * (((282 + k : ℤ) : ℝ) / 512) ^ 2) * ecoef ((((282 + k : ℤ) : ℝ)) * (-2 * π * (1 / SG4.aR) * (1 / (2 * 512)) / 512)) (-π * (1 / SG4.aR) * (1 / (2 * 512)) ^ 2) 3| ≤ ((2010019 : ℝ) / 500000000000000000000000) := fun k hk => by
  have hb0 := ev_A_4_bd_1; have hb1 := ev_A_4_bd_2; simp only [Bool.and_eq_true] at hb0 hb1
  have hchk := checkEserStream_of_forall 80 64 3 55340232221128654848 0 55267482437722 0 27633741218861 2790 282 ev_A_4_Ep_1 ev_A_4_Em_1 ev_A_4_Ep_2 ev_A_4_Em_2 ev_A_4_Ep_3 ev_A_4_Em_3 (fun r hr => by simpa using checkEserChk_sound 256 80 64 3 55340232221128654848 0 55267482437722 0 27633741218861 11 0 2790 282 _ _ _ _ _ _ ev_A_4_eser_3 r (by omega) (by omega))
  have hm := eser_step_sound (p := 1) hchk ev_A_4_al ev_A_4_tb (base := fun r => 2 / Real.sqrt SG4.aR * Real.exp (-π * (1 / SG4.aR) * (((282 + r : ℤ) : ℝ) / 512) ^ 2)) (δ0 := ((266536121 : ℝ) / 1000000000000000000000)) (δ1 := ((122017 : ℝ) / 97656250000000000000)) (M0 := (2 : ℝ) ^ 54 / 2 ^ 64 + ((266536121 : ℝ) / 1000000000000000000000)) (M1 := (2 : ℝ) ^ 43 / 2 ^ 64 + ((122017 : ℝ) / 97656250000000000000)) ev_A_4_E_1 ev_A_4_E_2 (fun r hr => abs_exact_le_of_cb (by omega) (by norm_num) hb0.1 hb0.2 (ev_A_4_E_1 r hr)) (fun r hr => abs_exact_le_of_cb (by omega) (by norm_num) hb1.1 hb1.2 (ev_A_4_E_2 r hr)) (by positivity) (by positivity) (by positivity) (by positivity) k hk
  refine hm.trans ?_
  have hkR : (k : ℝ) ≤ 2789 := by exact_mod_cast (by omega : k ≤ 2789)
  simp only [Int.cast_add, Int.cast_ofNat, Int.cast_natCast, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (282 : ℝ) + k)]
  norm_num; linarith only [hkR]
private lemma ev_A_4_E_4 : ∀ k < 2790, |(laneInt 80 ev_A_4_Ep_4 ev_A_4_Em_4 k : ℝ) / 2 ^ 64 - 2 / Real.sqrt SG4.aR * Real.exp (-π * (1 / SG4.aR) * (((282 + k : ℤ) : ℝ) / 512) ^ 2) * ecoef ((((282 + k : ℤ) : ℝ)) * (-2 * π * (1 / SG4.aR) * (1 / (2 * 512)) / 512)) (-π * (1 / SG4.aR) * (1 / (2 * 512)) ^ 2) 4| ≤ ((503729049 : ℝ) / 10000000000000000000000000000) := fun k hk => by
  have hb0 := ev_A_4_bd_2; have hb1 := ev_A_4_bd_3; simp only [Bool.and_eq_true] at hb0 hb1
  have hchk := checkEserStream_of_forall 80 64 4 55340232221128654848 0 55267482437722 0 27633741218861 2790 282 ev_A_4_Ep_2 ev_A_4_Em_2 ev_A_4_Ep_3 ev_A_4_Em_3 ev_A_4_Ep_4 ev_A_4_Em_4 (fun r hr => by simpa using checkEserChk_sound 256 80 64 4 55340232221128654848 0 55267482437722 0 27633741218861 11 0 2790 282 _ _ _ _ _ _ ev_A_4_eser_4 r (by omega) (by omega))
  have hm := eser_step_sound (p := 2) hchk ev_A_4_al ev_A_4_tb (base := fun r => 2 / Real.sqrt SG4.aR * Real.exp (-π * (1 / SG4.aR) * (((282 + r : ℤ) : ℝ) / 512) ^ 2)) (δ0 := ((122017 : ℝ) / 97656250000000000000)) (δ1 := ((2010019 : ℝ) / 500000000000000000000000)) (M0 := (2 : ℝ) ^ 43 / 2 ^ 64 + ((122017 : ℝ) / 97656250000000000000)) (M1 := (2 : ℝ) ^ 33 / 2 ^ 64 + ((2010019 : ℝ) / 500000000000000000000000)) ev_A_4_E_2 ev_A_4_E_3 (fun r hr => abs_exact_le_of_cb (by omega) (by norm_num) hb0.1 hb0.2 (ev_A_4_E_2 r hr)) (fun r hr => abs_exact_le_of_cb (by omega) (by norm_num) hb1.1 hb1.2 (ev_A_4_E_3 r hr)) (by positivity) (by positivity) (by positivity) (by positivity) k hk
  refine hm.trans ?_
  have hkR : (k : ℝ) ≤ 2789 := by exact_mod_cast (by omega : k ≤ 2789)
  simp only [Int.cast_add, Int.cast_ofNat, Int.cast_natCast, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (282 : ℝ) + k)]
  norm_num; linarith only [hkR]
private lemma ft_A_4_alu : |(((28296951008113761 : ℤ) - 0 : ℤ) : ℝ) / 2 ^ 64 - (2 * π * (1 / (2 * 512)) / 4)| ≤ 16 / 2 ^ 64 := by have h := pi_mul_near (by omega : 0 < 2048) c_ft_A_4_alu; convert h using 2; ring
private lemma ft_A_4_u_snd_0 : ∀ k < 881, |(laneInt 80 ft_A_4_up_0 ft_A_4_um_0 k : ℝ) / 2 ^ 64 - SG4.cR k * (2 * π * SG4.sR k * (1 / (2 * 512))) ^ 0 / (Nat.factorial 0 : ℝ)| ≤ 0 := fun k _ => by
  simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one, ft_A_4_up_0, ft_A_4_um_0]
  rw [laneInt_shiftLeft_16 (fun r => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) g4_cp_bd r) (Nat.pow_le_pow_right (by omega) (by omega))) (fun r => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) g4_cm_bd r) (Nat.pow_le_pow_right (by omega) (by omega))), SGroup.cR]
  dsimp only [SG4]; rw [sub_self, abs_zero]
private lemma ft_A_4_T_0 : ∀ r < 2048, |(laneInt 80 ft_A_4_Tp_0 ft_A_4_Tm_0 r : ℝ) / 2 ^ 64 - (∑ k ∈ range 881, I ^ 0 * Complex.ofReal (SG4.cR k * (2 * π * SG4.sR k * (1 / (2 * 512))) ^ 0 / (Nat.factorial 0 : ℝ)) * Complex.exp (2 * π * I * (k : ℂ) * (r : ℂ) / ((2048 : ℕ) : ℂ))).re| ≤ ((177554909 : ℝ) / 5000000000000000) := by
  have hch_bd := ch2048_bd; simp only [Bool.and_eq_true] at hch_bd
  rcases hch_bd with ⟨⟨⟨hcrp_b, hcrm_b⟩, hcip_b⟩, hcim_b⟩
  have ha_c := ft_A_4_a_0; simp only [Bool.and_eq_true] at ha_c
  rcases ha_c with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hup_b, hum_b⟩, harp_b⟩, harm_b⟩, haip_b⟩, haim_b⟩, _⟩, _⟩, hmr⟩, hmi⟩
  have hmrw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 881 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 4 0 881 _ _ _ _ _ _ hmr k (by omega) (by omega))
  have hmiw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 881 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 4 0 881 _ _ _ _ _ _ hmi k (by omega) (by omega))
  have ha_s := mul_real_chirp_sound hmrw hmiw ft_A_4_u_snd_0 (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hup_b hum_b (ft_A_4_u_snd_0 k hk)) (fun k hk => ch2048_sound k (by omega)) (fun k _ => by rw [show π * I * ((k : ℂ) ^ 2) / 2048 = (((π * ((k : ℝ) ^ 2) / 2048 : ℝ) : ℂ)) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]) (by positivity) (by positivity)
  have hL1p : ∑ k ∈ range 881, |SG4.cR k * (2 * π * SG4.sR k * (1 / (2 * 512))) ^ 0 / (Nat.factorial 0 : ℝ)| ≤ ((37590165493996214 : ℝ) / 2 ^ 48) * (2 * π * (880 / 4) * (1 / (2 * 512))) ^ 0 / (Nat.factorial 0 : ℝ) := by
    calc _ ≤ ∑ k ∈ range 881, |SG4.cR k| * ((2 * π * (880 / 4) * (1 / (2 * 512))) ^ 0 / (Nat.factorial 0 : ℝ)) := Finset.sum_le_sum fun k hk => by
          have hsr0 : 0 ≤ SG4.sR k := by unfold SGroup.sR; positivity
          rw [abs_div, abs_mul, abs_pow, abs_of_nonneg (a := 2 * π * SG4.sR k * (1 / (2 * 512))) (by positivity), abs_of_pos (a := (Nat.factorial 0 : ℝ)) (Nat.cast_pos.mpr (Nat.factorial_pos 0)), mul_div_assoc]
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 0) (by positivity)) (abs_nonneg _)
          have hsk : SG4.sR k ≤ (880 : ℝ) / 4 := by simp only [SG4, SGroup.sR, Nat.zero_add]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by have := Finset.mem_range.mp hk; omega : k ≤ 880)) (by positivity)
          have : 0 ≤ π := pi_pos.le; nlinarith only [hsk, this]
      _ = (∑ k ∈ range 881, |SG4.cR k|) * _ := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right SG4_l1 (by positivity)
  have hbt := bluestein_cert_sound (K := 881) (M := 2048) (shift := 880) (lenOut := 2048) (B := 65) (tol := 680564733841876926926749214863536422912) (cs := 256) (chunks := 8) (p := 0) (by omega) (by omega) rfl (by omega) (by norm_num) (by norm_num) (by norm_num) (fun k _ => cb_lane (by omega) (by norm_num) harp_b k) (fun k _ => cb_lane (by omega) (by norm_num) harm_b k) (fun k _ => cb_lane (by omega) (by norm_num) haip_b k) (fun k _ => cb_lane (by omega) (by norm_num) haim_b k) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrp_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrm_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcip_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcim_b d) (Nat.pow_le_pow_right (by omega) (by omega))) ha_s hL1p (fun d hd => ch2048_sound d (by omega)) (fun r hr => by rw [rotChirp_mod4 0]; exact norm_rotChirp_0 (ch2048_sound r (by omega))) (by positivity) (by positivity) ft_A_4_conv_0
  intro r hr; refine (hbt r hr).trans ?_; norm_num [Nat.factorial]
private lemma ft_A_4_u_snd_1 : ∀ k < 881, |(laneInt 80 ft_A_4_up_1 ft_A_4_um_1 k : ℝ) / 2 ^ 64 - SG4.cR k * (2 * π * SG4.sR k * (1 / (2 * 512))) ^ 1 / (Nat.factorial 1 : ℝ)| ≤ ((3053547 : ℝ) / 4000000000000000000000) := fun k hk => by
  have hap := ft_A_4_a_0; simp only [Bool.and_eq_true] at hap
  have hchk := checkEserStream_of_forall 80 64 1 36893488147419103232 28296951008113761 0 0 0 881 0 0 0 ft_A_4_up_0 ft_A_4_um_0 ft_A_4_up_1 ft_A_4_um_1 (fun r hr => by simpa using checkEserChk_sound 256 80 64 1 36893488147419103232 28296951008113761 0 0 0 4 0 881 0 0 0 _ _ _ _ ft_A_4_u_1 r (by omega) (by omega))
  have hm := mul_idx_scale_sound (by omega : 0 < 1) hchk ft_A_4_alu (u := fun r => SG4.cR r * (2 * π * SG4.sR r * (1 / (2 * 512))) ^ 0 / (Nat.factorial 0 : ℝ)) (δu := 0) (Mu := (2 : ℝ) ^ 64 / 2 ^ 64 + 0) ft_A_4_u_snd_0 (fun r hr => abs_exact_le_of_cb (by omega) (by norm_num) hap.1.1.1.1.1.1.1.1.1 hap.1.1.1.1.1.1.1.1.2 (ft_A_4_u_snd_0 r hr)) (by positivity) (by positivity) k hk
  rw [show SG4.cR k * (2 * π * SG4.sR k * (1 / (2 * 512))) ^ 1 / (Nat.factorial 1 : ℝ) = ((0 + (k : ℤ) : ℤ) : ℝ) * (2 * π * (1 / (2 * 512)) / 4) * (SG4.cR k * (2 * π * SG4.sR k * (1 / (2 * 512))) ^ 0 / (Nat.factorial 0 : ℝ)) / (1 : ℕ) by simp only [SG4, SGroup.sR, Nat.zero_add, Nat.factorial_succ, pow_succ]; push_cast; ring]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
  have hkR : (k : ℝ) ≤ 880 := by exact_mod_cast (by omega : k ≤ 880)
  norm_num; linarith only [hkR]
private lemma ft_A_4_T_1 : ∀ r < 2048, |(laneInt 80 ft_A_4_Tp_1 ft_A_4_Tm_1 r : ℝ) / 2 ^ 64 - (∑ k ∈ range 881, I ^ 1 * Complex.ofReal (SG4.cR k * (2 * π * SG4.sR k * (1 / (2 * 512))) ^ 1 / (Nat.factorial 1 : ℝ)) * Complex.exp (2 * π * I * (k : ℂ) * (r : ℂ) / ((2048 : ℕ) : ℂ))).re| ≤ ((247774887 : ℝ) / 10000000000000000) := by
  have hch_bd := ch2048_bd; simp only [Bool.and_eq_true] at hch_bd
  rcases hch_bd with ⟨⟨⟨hcrp_b, hcrm_b⟩, hcip_b⟩, hcim_b⟩
  have ha_c := ft_A_4_a_1; simp only [Bool.and_eq_true] at ha_c
  rcases ha_c with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hup_b, hum_b⟩, harp_b⟩, harm_b⟩, haip_b⟩, haim_b⟩, _⟩, _⟩, hmr⟩, hmi⟩
  have hmrw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 881 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 4 0 881 _ _ _ _ _ _ hmr k (by omega) (by omega))
  have hmiw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 881 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 4 0 881 _ _ _ _ _ _ hmi k (by omega) (by omega))
  have ha_s := mul_real_chirp_sound hmrw hmiw ft_A_4_u_snd_1 (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hup_b hum_b (ft_A_4_u_snd_1 k hk)) (fun k hk => ch2048_sound k (by omega)) (fun k _ => by rw [show π * I * ((k : ℂ) ^ 2) / 2048 = (((π * ((k : ℝ) ^ 2) / 2048 : ℝ) : ℂ)) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]) (by positivity) (by positivity)
  have hL1p : ∑ k ∈ range 881, |SG4.cR k * (2 * π * SG4.sR k * (1 / (2 * 512))) ^ 1 / (Nat.factorial 1 : ℝ)| ≤ ((37590165493996214 : ℝ) / 2 ^ 48) * (2 * π * (880 / 4) * (1 / (2 * 512))) ^ 1 / (Nat.factorial 1 : ℝ) := by
    calc _ ≤ ∑ k ∈ range 881, |SG4.cR k| * ((2 * π * (880 / 4) * (1 / (2 * 512))) ^ 1 / (Nat.factorial 1 : ℝ)) := Finset.sum_le_sum fun k hk => by
          have hsr0 : 0 ≤ SG4.sR k := by unfold SGroup.sR; positivity
          rw [abs_div, abs_mul, abs_pow, abs_of_nonneg (a := 2 * π * SG4.sR k * (1 / (2 * 512))) (by positivity), abs_of_pos (a := (Nat.factorial 1 : ℝ)) (Nat.cast_pos.mpr (Nat.factorial_pos 1)), mul_div_assoc]
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 1) (by positivity)) (abs_nonneg _)
          have hsk : SG4.sR k ≤ (880 : ℝ) / 4 := by simp only [SG4, SGroup.sR, Nat.zero_add]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by have := Finset.mem_range.mp hk; omega : k ≤ 880)) (by positivity)
          have : 0 ≤ π := pi_pos.le; nlinarith only [hsk, this]
      _ = (∑ k ∈ range 881, |SG4.cR k|) * _ := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right SG4_l1 (by positivity)
  have hbt := bluestein_cert_sound (K := 881) (M := 2048) (shift := 880) (lenOut := 2048) (B := 65) (tol := 680564733841876926926749214863536422912) (cs := 256) (chunks := 8) (p := 1) (by omega) (by omega) rfl (by omega) (by norm_num) (by norm_num) (by norm_num) (fun k _ => cb_lane (by omega) (by norm_num) harp_b k) (fun k _ => cb_lane (by omega) (by norm_num) harm_b k) (fun k _ => cb_lane (by omega) (by norm_num) haip_b k) (fun k _ => cb_lane (by omega) (by norm_num) haim_b k) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrp_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrm_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcip_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcim_b d) (Nat.pow_le_pow_right (by omega) (by omega))) ha_s hL1p (fun d hd => ch2048_sound d (by omega)) (fun r hr => by rw [rotChirp_mod4 1]; exact norm_rotChirp_1 (ch2048_sound r (by omega))) (by positivity) (by positivity) ft_A_4_conv_1
  have hpi := pi_bounds
  have hpow : (2 * π * (880 / 4) * (1 / (2 * 512))) ^ 1 ≤ (2 * (3141593 / 1000000) * (880 / 4) * (1 / (2 * 512))) ^ 1 := pow_le_pow_left₀ (by positivity) (by linarith only [hpi.2]) 1
  intro r hr; refine (hbt r hr).trans ?_
  norm_num [Nat.factorial] at hpow ⊢; linarith only [hpow]
private lemma ft_A_4_u_snd_2 : ∀ k < 881, |(laneInt 80 ft_A_4_up_2 ft_A_4_um_2 k : ℝ) / 2 ^ 64 - SG4.cR k * (2 * π * SG4.sR k * (1 / (2 * 512))) ^ 2 / (Nat.factorial 2 : ℝ)| ≤ ((706122861 : ℝ) / 1000000000000000000000000) := fun k hk => by
  have hap := ft_A_4_a_1; simp only [Bool.and_eq_true] at hap
  have hchk := checkEserStream_of_forall 80 64 2 36893488147419103232 28296951008113761 0 0 0 881 0 0 0 ft_A_4_up_1 ft_A_4_um_1 ft_A_4_up_2 ft_A_4_um_2 (fun r hr => by simpa using checkEserChk_sound 256 80 64 2 36893488147419103232 28296951008113761 0 0 0 4 0 881 0 0 0 _ _ _ _ ft_A_4_u_2 r (by omega) (by omega))
  have hm := mul_idx_scale_sound (by omega : 0 < 2) hchk ft_A_4_alu (u := fun r => SG4.cR r * (2 * π * SG4.sR r * (1 / (2 * 512))) ^ 1 / (Nat.factorial 1 : ℝ)) (δu := ((3053547 : ℝ) / 4000000000000000000000)) (Mu := (2 : ℝ) ^ 63 / 2 ^ 64 + ((3053547 : ℝ) / 4000000000000000000000)) ft_A_4_u_snd_1 (fun r hr => abs_exact_le_of_cb (by omega) (by norm_num) hap.1.1.1.1.1.1.1.1.1 hap.1.1.1.1.1.1.1.1.2 (ft_A_4_u_snd_1 r hr)) (by positivity) (by positivity) k hk
  rw [show SG4.cR k * (2 * π * SG4.sR k * (1 / (2 * 512))) ^ 2 / (Nat.factorial 2 : ℝ) = ((0 + (k : ℤ) : ℤ) : ℝ) * (2 * π * (1 / (2 * 512)) / 4) * (SG4.cR k * (2 * π * SG4.sR k * (1 / (2 * 512))) ^ 1 / (Nat.factorial 1 : ℝ)) / (2 : ℕ) by simp only [SG4, SGroup.sR, Nat.zero_add, Nat.factorial_succ, pow_succ]; push_cast; ring]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
  have hkR : (k : ℝ) ≤ 880 := by exact_mod_cast (by omega : k ≤ 880)
  norm_num; linarith only [hkR]
private lemma ft_A_4_T_2 : ∀ r < 2048, |(laneInt 80 ft_A_4_Tp_2 ft_A_4_Tm_2 r : ℝ) / 2 ^ 64 - (∑ k ∈ range 881, I ^ 2 * Complex.ofReal (SG4.cR k * (2 * π * SG4.sR k * (1 / (2 * 512))) ^ 2 / (Nat.factorial 2 : ℝ)) * Complex.exp (2 * π * I * (k : ℂ) * (r : ℂ) / ((2048 : ℕ) : ℂ))).re| ≤ ((35850221 : ℝ) / 2500000000000000) := by
  have hch_bd := ch2048_bd; simp only [Bool.and_eq_true] at hch_bd
  rcases hch_bd with ⟨⟨⟨hcrp_b, hcrm_b⟩, hcip_b⟩, hcim_b⟩
  have ha_c := ft_A_4_a_2; simp only [Bool.and_eq_true] at ha_c
  rcases ha_c with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hup_b, hum_b⟩, harp_b⟩, harm_b⟩, haip_b⟩, haim_b⟩, _⟩, _⟩, hmr⟩, hmi⟩
  have hmrw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 881 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 4 0 881 _ _ _ _ _ _ hmr k (by omega) (by omega))
  have hmiw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 881 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 4 0 881 _ _ _ _ _ _ hmi k (by omega) (by omega))
  have ha_s := mul_real_chirp_sound hmrw hmiw ft_A_4_u_snd_2 (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hup_b hum_b (ft_A_4_u_snd_2 k hk)) (fun k hk => ch2048_sound k (by omega)) (fun k _ => by rw [show π * I * ((k : ℂ) ^ 2) / 2048 = (((π * ((k : ℝ) ^ 2) / 2048 : ℝ) : ℂ)) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]) (by positivity) (by positivity)
  have hL1p : ∑ k ∈ range 881, |SG4.cR k * (2 * π * SG4.sR k * (1 / (2 * 512))) ^ 2 / (Nat.factorial 2 : ℝ)| ≤ ((37590165493996214 : ℝ) / 2 ^ 48) * (2 * π * (880 / 4) * (1 / (2 * 512))) ^ 2 / (Nat.factorial 2 : ℝ) := by
    calc _ ≤ ∑ k ∈ range 881, |SG4.cR k| * ((2 * π * (880 / 4) * (1 / (2 * 512))) ^ 2 / (Nat.factorial 2 : ℝ)) := Finset.sum_le_sum fun k hk => by
          have hsr0 : 0 ≤ SG4.sR k := by unfold SGroup.sR; positivity
          rw [abs_div, abs_mul, abs_pow, abs_of_nonneg (a := 2 * π * SG4.sR k * (1 / (2 * 512))) (by positivity), abs_of_pos (a := (Nat.factorial 2 : ℝ)) (Nat.cast_pos.mpr (Nat.factorial_pos 2)), mul_div_assoc]
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 2) (by positivity)) (abs_nonneg _)
          have hsk : SG4.sR k ≤ (880 : ℝ) / 4 := by simp only [SG4, SGroup.sR, Nat.zero_add]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by have := Finset.mem_range.mp hk; omega : k ≤ 880)) (by positivity)
          have : 0 ≤ π := pi_pos.le; nlinarith only [hsk, this]
      _ = (∑ k ∈ range 881, |SG4.cR k|) * _ := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right SG4_l1 (by positivity)
  have hbt := bluestein_cert_sound (K := 881) (M := 2048) (shift := 880) (lenOut := 2048) (B := 65) (tol := 680564733841876926926749214863536422912) (cs := 256) (chunks := 8) (p := 2) (by omega) (by omega) rfl (by omega) (by norm_num) (by norm_num) (by norm_num) (fun k _ => cb_lane (by omega) (by norm_num) harp_b k) (fun k _ => cb_lane (by omega) (by norm_num) harm_b k) (fun k _ => cb_lane (by omega) (by norm_num) haip_b k) (fun k _ => cb_lane (by omega) (by norm_num) haim_b k) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrp_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrm_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcip_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcim_b d) (Nat.pow_le_pow_right (by omega) (by omega))) ha_s hL1p (fun d hd => ch2048_sound d (by omega)) (fun r hr => by rw [rotChirp_mod4 2]; exact norm_rotChirp_2 (ch2048_sound r (by omega))) (by positivity) (by positivity) ft_A_4_conv_2
  have hpi := pi_bounds
  have hpow : (2 * π * (880 / 4) * (1 / (2 * 512))) ^ 2 ≤ (2 * (3141593 / 1000000) * (880 / 4) * (1 / (2 * 512))) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith only [hpi.2]) 2
  intro r hr; refine (hbt r hr).trans ?_
  norm_num [Nat.factorial] at hpow ⊢; linarith only [hpow]
private lemma ft_A_4_u_snd_3 : ∀ k < 881, |(laneInt 80 ft_A_4_up_3 ft_A_4_um_3 k : ℝ) / 2 ^ 64 - SG4.cR k * (2 * π * SG4.sR k * (1 / (2 * 512))) ^ 3 / (Nat.factorial 3 : ℝ)| ≤ ((5959269 : ℝ) / 15625000000000000000000) := fun k hk => by
  have hap := ft_A_4_a_2; simp only [Bool.and_eq_true] at hap
  have hchk := checkEserStream_of_forall 80 64 3 55340232221128654848 28296951008113761 0 0 0 881 0 0 0 ft_A_4_up_2 ft_A_4_um_2 ft_A_4_up_3 ft_A_4_um_3 (fun r hr => by simpa using checkEserChk_sound 256 80 64 3 55340232221128654848 28296951008113761 0 0 0 4 0 881 0 0 0 _ _ _ _ ft_A_4_u_3 r (by omega) (by omega))
  have hm := mul_idx_scale_sound (by omega : 0 < 3) hchk ft_A_4_alu (u := fun r => SG4.cR r * (2 * π * SG4.sR r * (1 / (2 * 512))) ^ 2 / (Nat.factorial 2 : ℝ)) (δu := ((706122861 : ℝ) / 1000000000000000000000000)) (Mu := (2 : ℝ) ^ 62 / 2 ^ 64 + ((706122861 : ℝ) / 1000000000000000000000000)) ft_A_4_u_snd_2 (fun r hr => abs_exact_le_of_cb (by omega) (by norm_num) hap.1.1.1.1.1.1.1.1.1 hap.1.1.1.1.1.1.1.1.2 (ft_A_4_u_snd_2 r hr)) (by positivity) (by positivity) k hk
  rw [show SG4.cR k * (2 * π * SG4.sR k * (1 / (2 * 512))) ^ 3 / (Nat.factorial 3 : ℝ) = ((0 + (k : ℤ) : ℤ) : ℝ) * (2 * π * (1 / (2 * 512)) / 4) * (SG4.cR k * (2 * π * SG4.sR k * (1 / (2 * 512))) ^ 2 / (Nat.factorial 2 : ℝ)) / (3 : ℕ) by simp only [SG4, SGroup.sR, Nat.zero_add, Nat.factorial_succ, pow_succ]; push_cast; ring]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
  have hkR : (k : ℝ) ≤ 880 := by exact_mod_cast (by omega : k ≤ 880)
  norm_num; linarith only [hkR]
private lemma ft_A_4_T_3 : ∀ r < 2048, |(laneInt 80 ft_A_4_Tp_3 ft_A_4_Tm_3 r : ℝ) / 2 ^ 64 - (∑ k ∈ range 881, I ^ 3 * Complex.ofReal (SG4.cR k * (2 * π * SG4.sR k * (1 / (2 * 512))) ^ 3 / (Nat.factorial 3 : ℝ)) * Complex.exp (2 * π * I * (k : ℂ) * (r : ℂ) / ((2048 : ℕ) : ℂ))).re| ≤ ((20361481 : ℝ) / 4000000000000000) := by
  have hch_bd := ch2048_bd; simp only [Bool.and_eq_true] at hch_bd
  rcases hch_bd with ⟨⟨⟨hcrp_b, hcrm_b⟩, hcip_b⟩, hcim_b⟩
  have ha_c := ft_A_4_a_3; simp only [Bool.and_eq_true] at ha_c
  rcases ha_c with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hup_b, hum_b⟩, harp_b⟩, harm_b⟩, haip_b⟩, haim_b⟩, _⟩, _⟩, hmr⟩, hmi⟩
  have hmrw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 881 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 4 0 881 _ _ _ _ _ _ hmr k (by omega) (by omega))
  have hmiw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 881 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 4 0 881 _ _ _ _ _ _ hmi k (by omega) (by omega))
  have ha_s := mul_real_chirp_sound hmrw hmiw ft_A_4_u_snd_3 (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hup_b hum_b (ft_A_4_u_snd_3 k hk)) (fun k hk => ch2048_sound k (by omega)) (fun k _ => by rw [show π * I * ((k : ℂ) ^ 2) / 2048 = (((π * ((k : ℝ) ^ 2) / 2048 : ℝ) : ℂ)) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]) (by positivity) (by positivity)
  have hL1p : ∑ k ∈ range 881, |SG4.cR k * (2 * π * SG4.sR k * (1 / (2 * 512))) ^ 3 / (Nat.factorial 3 : ℝ)| ≤ ((37590165493996214 : ℝ) / 2 ^ 48) * (2 * π * (880 / 4) * (1 / (2 * 512))) ^ 3 / (Nat.factorial 3 : ℝ) := by
    calc _ ≤ ∑ k ∈ range 881, |SG4.cR k| * ((2 * π * (880 / 4) * (1 / (2 * 512))) ^ 3 / (Nat.factorial 3 : ℝ)) := Finset.sum_le_sum fun k hk => by
          have hsr0 : 0 ≤ SG4.sR k := by unfold SGroup.sR; positivity
          rw [abs_div, abs_mul, abs_pow, abs_of_nonneg (a := 2 * π * SG4.sR k * (1 / (2 * 512))) (by positivity), abs_of_pos (a := (Nat.factorial 3 : ℝ)) (Nat.cast_pos.mpr (Nat.factorial_pos 3)), mul_div_assoc]
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 3) (by positivity)) (abs_nonneg _)
          have hsk : SG4.sR k ≤ (880 : ℝ) / 4 := by simp only [SG4, SGroup.sR, Nat.zero_add]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by have := Finset.mem_range.mp hk; omega : k ≤ 880)) (by positivity)
          have : 0 ≤ π := pi_pos.le; nlinarith only [hsk, this]
      _ = (∑ k ∈ range 881, |SG4.cR k|) * _ := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right SG4_l1 (by positivity)
  have hbt := bluestein_cert_sound (K := 881) (M := 2048) (shift := 880) (lenOut := 2048) (B := 65) (tol := 680564733841876926926749214863536422912) (cs := 256) (chunks := 8) (p := 3) (by omega) (by omega) rfl (by omega) (by norm_num) (by norm_num) (by norm_num) (fun k _ => cb_lane (by omega) (by norm_num) harp_b k) (fun k _ => cb_lane (by omega) (by norm_num) harm_b k) (fun k _ => cb_lane (by omega) (by norm_num) haip_b k) (fun k _ => cb_lane (by omega) (by norm_num) haim_b k) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrp_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrm_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcip_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcim_b d) (Nat.pow_le_pow_right (by omega) (by omega))) ha_s hL1p (fun d hd => ch2048_sound d (by omega)) (fun r hr => by rw [rotChirp_mod4 3]; exact norm_rotChirp_3 (ch2048_sound r (by omega))) (by positivity) (by positivity) ft_A_4_conv_3
  have hpi := pi_bounds
  have hpow : (2 * π * (880 / 4) * (1 / (2 * 512))) ^ 3 ≤ (2 * (3141593 / 1000000) * (880 / 4) * (1 / (2 * 512))) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith only [hpi.2]) 3
  intro r hr; refine (hbt r hr).trans ?_
  norm_num [Nat.factorial] at hpow ⊢; linarith only [hpow]
private lemma ft_A_4_u_snd_4 : ∀ k < 881, |(laneInt 80 ft_A_4_up_4 ft_A_4_um_4 k : ℝ) / 2 ^ 64 - SG4.cR k * (2 * π * SG4.sR k * (1 / (2 * 512))) ^ 4 / (Nat.factorial 4 : ℝ)| ≤ ((35169463 : ℝ) / 250000000000000000000000) := fun k hk => by
  have hap := ft_A_4_a_3; simp only [Bool.and_eq_true] at hap
  have hchk := checkEserStream_of_forall 80 64 4 55340232221128654848 28296951008113761 0 0 0 881 0 0 0 ft_A_4_up_3 ft_A_4_um_3 ft_A_4_up_4 ft_A_4_um_4 (fun r hr => by simpa using checkEserChk_sound 256 80 64 4 55340232221128654848 28296951008113761 0 0 0 4 0 881 0 0 0 _ _ _ _ ft_A_4_u_4 r (by omega) (by omega))
  have hm := mul_idx_scale_sound (by omega : 0 < 4) hchk ft_A_4_alu (u := fun r => SG4.cR r * (2 * π * SG4.sR r * (1 / (2 * 512))) ^ 3 / (Nat.factorial 3 : ℝ)) (δu := ((5959269 : ℝ) / 15625000000000000000000)) (Mu := (2 : ℝ) ^ 60 / 2 ^ 64 + ((5959269 : ℝ) / 15625000000000000000000)) ft_A_4_u_snd_3 (fun r hr => abs_exact_le_of_cb (by omega) (by norm_num) hap.1.1.1.1.1.1.1.1.1 hap.1.1.1.1.1.1.1.1.2 (ft_A_4_u_snd_3 r hr)) (by positivity) (by positivity) k hk
  rw [show SG4.cR k * (2 * π * SG4.sR k * (1 / (2 * 512))) ^ 4 / (Nat.factorial 4 : ℝ) = ((0 + (k : ℤ) : ℤ) : ℝ) * (2 * π * (1 / (2 * 512)) / 4) * (SG4.cR k * (2 * π * SG4.sR k * (1 / (2 * 512))) ^ 3 / (Nat.factorial 3 : ℝ)) / (4 : ℕ) by simp only [SG4, SGroup.sR, Nat.zero_add, Nat.factorial_succ, pow_succ]; push_cast; ring]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
  have hkR : (k : ℝ) ≤ 880 := by exact_mod_cast (by omega : k ≤ 880)
  norm_num; linarith only [hkR]
private lemma ft_A_4_T_4 : ∀ r < 2048, |(laneInt 80 ft_A_4_Tp_4 ft_A_4_Tm_4 r : ℝ) / 2 ^ 64 - (∑ k ∈ range 881, I ^ 4 * Complex.ofReal (SG4.cR k * (2 * π * SG4.sR k * (1 / (2 * 512))) ^ 4 / (Nat.factorial 4 : ℝ)) * Complex.exp (2 * π * I * (k : ℂ) * (r : ℂ) / ((2048 : ℕ) : ℂ))).re| ≤ ((12466769 : ℝ) / 6250000000000000) := by
  have hch_bd := ch2048_bd; simp only [Bool.and_eq_true] at hch_bd
  rcases hch_bd with ⟨⟨⟨hcrp_b, hcrm_b⟩, hcip_b⟩, hcim_b⟩
  have ha_c := ft_A_4_a_4; simp only [Bool.and_eq_true] at ha_c
  rcases ha_c with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hup_b, hum_b⟩, harp_b⟩, harm_b⟩, haip_b⟩, haim_b⟩, _⟩, _⟩, hmr⟩, hmi⟩
  have hmrw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 881 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 4 0 881 _ _ _ _ _ _ hmr k (by omega) (by omega))
  have hmiw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 881 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 4 0 881 _ _ _ _ _ _ hmi k (by omega) (by omega))
  have ha_s := mul_real_chirp_sound hmrw hmiw ft_A_4_u_snd_4 (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hup_b hum_b (ft_A_4_u_snd_4 k hk)) (fun k hk => ch2048_sound k (by omega)) (fun k _ => by rw [show π * I * ((k : ℂ) ^ 2) / 2048 = (((π * ((k : ℝ) ^ 2) / 2048 : ℝ) : ℂ)) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]) (by positivity) (by positivity)
  have hL1p : ∑ k ∈ range 881, |SG4.cR k * (2 * π * SG4.sR k * (1 / (2 * 512))) ^ 4 / (Nat.factorial 4 : ℝ)| ≤ ((37590165493996214 : ℝ) / 2 ^ 48) * (2 * π * (880 / 4) * (1 / (2 * 512))) ^ 4 / (Nat.factorial 4 : ℝ) := by
    calc _ ≤ ∑ k ∈ range 881, |SG4.cR k| * ((2 * π * (880 / 4) * (1 / (2 * 512))) ^ 4 / (Nat.factorial 4 : ℝ)) := Finset.sum_le_sum fun k hk => by
          have hsr0 : 0 ≤ SG4.sR k := by unfold SGroup.sR; positivity
          rw [abs_div, abs_mul, abs_pow, abs_of_nonneg (a := 2 * π * SG4.sR k * (1 / (2 * 512))) (by positivity), abs_of_pos (a := (Nat.factorial 4 : ℝ)) (Nat.cast_pos.mpr (Nat.factorial_pos 4)), mul_div_assoc]
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 4) (by positivity)) (abs_nonneg _)
          have hsk : SG4.sR k ≤ (880 : ℝ) / 4 := by simp only [SG4, SGroup.sR, Nat.zero_add]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by have := Finset.mem_range.mp hk; omega : k ≤ 880)) (by positivity)
          have : 0 ≤ π := pi_pos.le; nlinarith only [hsk, this]
      _ = (∑ k ∈ range 881, |SG4.cR k|) * _ := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right SG4_l1 (by positivity)
  have hbt := bluestein_cert_sound (K := 881) (M := 2048) (shift := 880) (lenOut := 2048) (B := 65) (tol := 680564733841876926926749214863536422912) (cs := 256) (chunks := 8) (p := 4) (by omega) (by omega) rfl (by omega) (by norm_num) (by norm_num) (by norm_num) (fun k _ => cb_lane (by omega) (by norm_num) harp_b k) (fun k _ => cb_lane (by omega) (by norm_num) harm_b k) (fun k _ => cb_lane (by omega) (by norm_num) haip_b k) (fun k _ => cb_lane (by omega) (by norm_num) haim_b k) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrp_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrm_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcip_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcim_b d) (Nat.pow_le_pow_right (by omega) (by omega))) ha_s hL1p (fun d hd => ch2048_sound d (by omega)) (fun r hr => by rw [rotChirp_mod4 4]; exact norm_rotChirp_0 (ch2048_sound r (by omega))) (by positivity) (by positivity) ft_A_4_conv_4
  have hpi := pi_bounds
  have hpow : (2 * π * (880 / 4) * (1 / (2 * 512))) ^ 4 ≤ (2 * (3141593 / 1000000) * (880 / 4) * (1 / (2 * 512))) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith only [hpi.2]) 4
  intro r hr; refine (hbt r hr).trans ?_
  norm_num [Nat.factorial] at hpow ⊢; linarith only [hpow]
private lemma ft_A_4_u_snd_5 : ∀ k < 881, |(laneInt 80 ft_A_4_up_5 ft_A_4_um_5 k : ℝ) / 2 ^ 64 - SG4.cR k * (2 * π * SG4.sR k * (1 / (2 * 512))) ^ 5 / (Nat.factorial 5 : ℝ)| ≤ ((53492689 : ℝ) / 1250000000000000000000000) := fun k hk => by
  have hap := ft_A_4_a_4; simp only [Bool.and_eq_true] at hap
  have hchk := checkEserStream_of_forall 80 64 5 73786976294838206464 28296951008113761 0 0 0 881 0 0 0 ft_A_4_up_4 ft_A_4_um_4 ft_A_4_up_5 ft_A_4_um_5 (fun r hr => by simpa using checkEserChk_sound 256 80 64 5 73786976294838206464 28296951008113761 0 0 0 4 0 881 0 0 0 _ _ _ _ ft_A_4_u_5 r (by omega) (by omega))
  have hm := mul_idx_scale_sound (by omega : 0 < 5) hchk ft_A_4_alu (u := fun r => SG4.cR r * (2 * π * SG4.sR r * (1 / (2 * 512))) ^ 4 / (Nat.factorial 4 : ℝ)) (δu := ((35169463 : ℝ) / 250000000000000000000000)) (Mu := (2 : ℝ) ^ 59 / 2 ^ 64 + ((35169463 : ℝ) / 250000000000000000000000)) ft_A_4_u_snd_4 (fun r hr => abs_exact_le_of_cb (by omega) (by norm_num) hap.1.1.1.1.1.1.1.1.1 hap.1.1.1.1.1.1.1.1.2 (ft_A_4_u_snd_4 r hr)) (by positivity) (by positivity) k hk
  rw [show SG4.cR k * (2 * π * SG4.sR k * (1 / (2 * 512))) ^ 5 / (Nat.factorial 5 : ℝ) = ((0 + (k : ℤ) : ℤ) : ℝ) * (2 * π * (1 / (2 * 512)) / 4) * (SG4.cR k * (2 * π * SG4.sR k * (1 / (2 * 512))) ^ 4 / (Nat.factorial 4 : ℝ)) / (5 : ℕ) by simp only [SG4, SGroup.sR, Nat.zero_add, Nat.factorial_succ, pow_succ]; push_cast; ring]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
  have hkR : (k : ℝ) ≤ 880 := by exact_mod_cast (by omega : k ≤ 880)
  norm_num; linarith only [hkR]
private lemma ft_A_4_T_5 : ∀ r < 2048, |(laneInt 80 ft_A_4_Tp_5 ft_A_4_Tm_5 r : ℝ) / 2 ^ 64 - (∑ k ∈ range 881, I ^ 5 * Complex.ofReal (SG4.cR k * (2 * π * SG4.sR k * (1 / (2 * 512))) ^ 5 / (Nat.factorial 5 : ℝ)) * Complex.exp (2 * π * I * (k : ℂ) * (r : ℂ) / ((2048 : ℕ) : ℂ))).re| ≤ ((521515643 : ℝ) / 1000000000000000000) := by
  have hch_bd := ch2048_bd; simp only [Bool.and_eq_true] at hch_bd
  rcases hch_bd with ⟨⟨⟨hcrp_b, hcrm_b⟩, hcip_b⟩, hcim_b⟩
  have ha_c := ft_A_4_a_5; simp only [Bool.and_eq_true] at ha_c
  rcases ha_c with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hup_b, hum_b⟩, harp_b⟩, harm_b⟩, haip_b⟩, haim_b⟩, _⟩, _⟩, hmr⟩, hmi⟩
  have hmrw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 881 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 4 0 881 _ _ _ _ _ _ hmr k (by omega) (by omega))
  have hmiw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 881 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 4 0 881 _ _ _ _ _ _ hmi k (by omega) (by omega))
  have ha_s := mul_real_chirp_sound hmrw hmiw ft_A_4_u_snd_5 (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hup_b hum_b (ft_A_4_u_snd_5 k hk)) (fun k hk => ch2048_sound k (by omega)) (fun k _ => by rw [show π * I * ((k : ℂ) ^ 2) / 2048 = (((π * ((k : ℝ) ^ 2) / 2048 : ℝ) : ℂ)) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]) (by positivity) (by positivity)
  have hL1p : ∑ k ∈ range 881, |SG4.cR k * (2 * π * SG4.sR k * (1 / (2 * 512))) ^ 5 / (Nat.factorial 5 : ℝ)| ≤ ((37590165493996214 : ℝ) / 2 ^ 48) * (2 * π * (880 / 4) * (1 / (2 * 512))) ^ 5 / (Nat.factorial 5 : ℝ) := by
    calc _ ≤ ∑ k ∈ range 881, |SG4.cR k| * ((2 * π * (880 / 4) * (1 / (2 * 512))) ^ 5 / (Nat.factorial 5 : ℝ)) := Finset.sum_le_sum fun k hk => by
          have hsr0 : 0 ≤ SG4.sR k := by unfold SGroup.sR; positivity
          rw [abs_div, abs_mul, abs_pow, abs_of_nonneg (a := 2 * π * SG4.sR k * (1 / (2 * 512))) (by positivity), abs_of_pos (a := (Nat.factorial 5 : ℝ)) (Nat.cast_pos.mpr (Nat.factorial_pos 5)), mul_div_assoc]
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 5) (by positivity)) (abs_nonneg _)
          have hsk : SG4.sR k ≤ (880 : ℝ) / 4 := by simp only [SG4, SGroup.sR, Nat.zero_add]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by have := Finset.mem_range.mp hk; omega : k ≤ 880)) (by positivity)
          have : 0 ≤ π := pi_pos.le; nlinarith only [hsk, this]
      _ = (∑ k ∈ range 881, |SG4.cR k|) * _ := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right SG4_l1 (by positivity)
  have hbt := bluestein_cert_sound (K := 881) (M := 2048) (shift := 880) (lenOut := 2048) (B := 65) (tol := 680564733841876926926749214863536422912) (cs := 256) (chunks := 8) (p := 5) (by omega) (by omega) rfl (by omega) (by norm_num) (by norm_num) (by norm_num) (fun k _ => cb_lane (by omega) (by norm_num) harp_b k) (fun k _ => cb_lane (by omega) (by norm_num) harm_b k) (fun k _ => cb_lane (by omega) (by norm_num) haip_b k) (fun k _ => cb_lane (by omega) (by norm_num) haim_b k) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrp_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrm_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcip_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcim_b d) (Nat.pow_le_pow_right (by omega) (by omega))) ha_s hL1p (fun d hd => ch2048_sound d (by omega)) (fun r hr => by rw [rotChirp_mod4 5]; exact norm_rotChirp_1 (ch2048_sound r (by omega))) (by positivity) (by positivity) ft_A_4_conv_5
  have hpi := pi_bounds
  have hpow : (2 * π * (880 / 4) * (1 / (2 * 512))) ^ 5 ≤ (2 * (3141593 / 1000000) * (880 / 4) * (1 / (2 * 512))) ^ 5 := pow_le_pow_left₀ (by positivity) (by linarith only [hpi.2]) 5
  intro r hr; refine (hbt r hr).trans ?_
  norm_num [Nat.factorial] at hpow ⊢; linarith only [hpow]
private lemma ft_A_4_u_snd_6 : ∀ k < 881, |(laneInt 80 ft_A_4_up_6 ft_A_4_um_6 k : ℝ) / 2 ^ 64 - SG4.cR k * (2 * π * SG4.sR k * (1 / (2 * 512))) ^ 6 / (Nat.factorial 6 : ℝ)| ≤ ((2131597 : ℝ) / 200000000000000000000000) := fun k hk => by
  have hap := ft_A_4_a_5; simp only [Bool.and_eq_true] at hap
  have hchk := checkEserStream_of_forall 80 64 6 73786976294838206464 28296951008113761 0 0 0 881 0 0 0 ft_A_4_up_5 ft_A_4_um_5 ft_A_4_up_6 ft_A_4_um_6 (fun r hr => by simpa using checkEserChk_sound 256 80 64 6 73786976294838206464 28296951008113761 0 0 0 4 0 881 0 0 0 _ _ _ _ ft_A_4_u_6 r (by omega) (by omega))
  have hm := mul_idx_scale_sound (by omega : 0 < 6) hchk ft_A_4_alu (u := fun r => SG4.cR r * (2 * π * SG4.sR r * (1 / (2 * 512))) ^ 5 / (Nat.factorial 5 : ℝ)) (δu := ((53492689 : ℝ) / 1250000000000000000000000)) (Mu := (2 : ℝ) ^ 57 / 2 ^ 64 + ((53492689 : ℝ) / 1250000000000000000000000)) ft_A_4_u_snd_5 (fun r hr => abs_exact_le_of_cb (by omega) (by norm_num) hap.1.1.1.1.1.1.1.1.1 hap.1.1.1.1.1.1.1.1.2 (ft_A_4_u_snd_5 r hr)) (by positivity) (by positivity) k hk
  rw [show SG4.cR k * (2 * π * SG4.sR k * (1 / (2 * 512))) ^ 6 / (Nat.factorial 6 : ℝ) = ((0 + (k : ℤ) : ℤ) : ℝ) * (2 * π * (1 / (2 * 512)) / 4) * (SG4.cR k * (2 * π * SG4.sR k * (1 / (2 * 512))) ^ 5 / (Nat.factorial 5 : ℝ)) / (6 : ℕ) by simp only [SG4, SGroup.sR, Nat.zero_add, Nat.factorial_succ, pow_succ]; push_cast; ring]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
  have hkR : (k : ℝ) ≤ 880 := by exact_mod_cast (by omega : k ≤ 880)
  norm_num; linarith only [hkR]
private lemma ft_A_4_T_6 : ∀ r < 2048, |(laneInt 80 ft_A_4_Tp_6 ft_A_4_Tm_6 r : ℝ) / 2 ^ 64 - (∑ k ∈ range 881, I ^ 6 * Complex.ofReal (SG4.cR k * (2 * π * SG4.sR k * (1 / (2 * 512))) ^ 6 / (Nat.factorial 6 : ℝ)) * Complex.exp (2 * π * I * (k : ℂ) * (r : ℂ) / ((2048 : ℕ) : ℂ))).re| ≤ ((122659297 : ℝ) / 1000000000000000000) := by
  have hch_bd := ch2048_bd; simp only [Bool.and_eq_true] at hch_bd
  rcases hch_bd with ⟨⟨⟨hcrp_b, hcrm_b⟩, hcip_b⟩, hcim_b⟩
  have ha_c := ft_A_4_a_6; simp only [Bool.and_eq_true] at ha_c
  rcases ha_c with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hup_b, hum_b⟩, harp_b⟩, harm_b⟩, haip_b⟩, haim_b⟩, _⟩, _⟩, hmr⟩, hmi⟩
  have hmrw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 881 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 4 0 881 _ _ _ _ _ _ hmr k (by omega) (by omega))
  have hmiw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 881 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 4 0 881 _ _ _ _ _ _ hmi k (by omega) (by omega))
  have ha_s := mul_real_chirp_sound hmrw hmiw ft_A_4_u_snd_6 (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hup_b hum_b (ft_A_4_u_snd_6 k hk)) (fun k hk => ch2048_sound k (by omega)) (fun k _ => by rw [show π * I * ((k : ℂ) ^ 2) / 2048 = (((π * ((k : ℝ) ^ 2) / 2048 : ℝ) : ℂ)) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]) (by positivity) (by positivity)
  have hL1p : ∑ k ∈ range 881, |SG4.cR k * (2 * π * SG4.sR k * (1 / (2 * 512))) ^ 6 / (Nat.factorial 6 : ℝ)| ≤ ((37590165493996214 : ℝ) / 2 ^ 48) * (2 * π * (880 / 4) * (1 / (2 * 512))) ^ 6 / (Nat.factorial 6 : ℝ) := by
    calc _ ≤ ∑ k ∈ range 881, |SG4.cR k| * ((2 * π * (880 / 4) * (1 / (2 * 512))) ^ 6 / (Nat.factorial 6 : ℝ)) := Finset.sum_le_sum fun k hk => by
          have hsr0 : 0 ≤ SG4.sR k := by unfold SGroup.sR; positivity
          rw [abs_div, abs_mul, abs_pow, abs_of_nonneg (a := 2 * π * SG4.sR k * (1 / (2 * 512))) (by positivity), abs_of_pos (a := (Nat.factorial 6 : ℝ)) (Nat.cast_pos.mpr (Nat.factorial_pos 6)), mul_div_assoc]
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 6) (by positivity)) (abs_nonneg _)
          have hsk : SG4.sR k ≤ (880 : ℝ) / 4 := by simp only [SG4, SGroup.sR, Nat.zero_add]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by have := Finset.mem_range.mp hk; omega : k ≤ 880)) (by positivity)
          have : 0 ≤ π := pi_pos.le; nlinarith only [hsk, this]
      _ = (∑ k ∈ range 881, |SG4.cR k|) * _ := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right SG4_l1 (by positivity)
  have hbt := bluestein_cert_sound (K := 881) (M := 2048) (shift := 880) (lenOut := 2048) (B := 65) (tol := 680564733841876926926749214863536422912) (cs := 256) (chunks := 8) (p := 6) (by omega) (by omega) rfl (by omega) (by norm_num) (by norm_num) (by norm_num) (fun k _ => cb_lane (by omega) (by norm_num) harp_b k) (fun k _ => cb_lane (by omega) (by norm_num) harm_b k) (fun k _ => cb_lane (by omega) (by norm_num) haip_b k) (fun k _ => cb_lane (by omega) (by norm_num) haim_b k) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrp_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrm_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcip_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcim_b d) (Nat.pow_le_pow_right (by omega) (by omega))) ha_s hL1p (fun d hd => ch2048_sound d (by omega)) (fun r hr => by rw [rotChirp_mod4 6]; exact norm_rotChirp_2 (ch2048_sound r (by omega))) (by positivity) (by positivity) ft_A_4_conv_6
  have hpi := pi_bounds
  have hpow : (2 * π * (880 / 4) * (1 / (2 * 512))) ^ 6 ≤ (2 * (3141593 / 1000000) * (880 / 4) * (1 / (2 * 512))) ^ 6 := pow_le_pow_left₀ (by positivity) (by linarith only [hpi.2]) 6
  intro r hr; refine (hbt r hr).trans ?_
  norm_num [Nat.factorial] at hpow ⊢; linarith only [hpow]
private lemma ft_A_4_u_snd_7 : ∀ k < 881, |(laneInt 80 ft_A_4_up_7 ft_A_4_um_7 k : ℝ) / 2 ^ 64 - SG4.cR k * (2 * π * SG4.sR k * (1 / (2 * 512))) ^ 7 / (Nat.factorial 7 : ℝ)| ≤ ((115350539 : ℝ) / 50000000000000000000000000) := fun k hk => by
  have hap := ft_A_4_a_6; simp only [Bool.and_eq_true] at hap
  have hchk := checkEserStream_of_forall 80 64 7 92233720368547758080 28296951008113761 0 0 0 881 0 0 0 ft_A_4_up_6 ft_A_4_um_6 ft_A_4_up_7 ft_A_4_um_7 (fun r hr => by simpa using checkEserChk_sound 256 80 64 7 92233720368547758080 28296951008113761 0 0 0 4 0 881 0 0 0 _ _ _ _ ft_A_4_u_7 r (by omega) (by omega))
  have hm := mul_idx_scale_sound (by omega : 0 < 7) hchk ft_A_4_alu (u := fun r => SG4.cR r * (2 * π * SG4.sR r * (1 / (2 * 512))) ^ 6 / (Nat.factorial 6 : ℝ)) (δu := ((2131597 : ℝ) / 200000000000000000000000)) (Mu := (2 : ℝ) ^ 55 / 2 ^ 64 + ((2131597 : ℝ) / 200000000000000000000000)) ft_A_4_u_snd_6 (fun r hr => abs_exact_le_of_cb (by omega) (by norm_num) hap.1.1.1.1.1.1.1.1.1 hap.1.1.1.1.1.1.1.1.2 (ft_A_4_u_snd_6 r hr)) (by positivity) (by positivity) k hk
  rw [show SG4.cR k * (2 * π * SG4.sR k * (1 / (2 * 512))) ^ 7 / (Nat.factorial 7 : ℝ) = ((0 + (k : ℤ) : ℤ) : ℝ) * (2 * π * (1 / (2 * 512)) / 4) * (SG4.cR k * (2 * π * SG4.sR k * (1 / (2 * 512))) ^ 6 / (Nat.factorial 6 : ℝ)) / (7 : ℕ) by simp only [SG4, SGroup.sR, Nat.zero_add, Nat.factorial_succ, pow_succ]; push_cast; ring]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
  have hkR : (k : ℝ) ≤ 880 := by exact_mod_cast (by omega : k ≤ 880)
  norm_num; linarith only [hkR]
private lemma ft_A_4_T_7 : ∀ r < 2048, |(laneInt 80 ft_A_4_Tp_7 ft_A_4_Tm_7 r : ℝ) / 2 ^ 64 - (∑ k ∈ range 881, I ^ 7 * Complex.ofReal (SG4.cR k * (2 * π * SG4.sR k * (1 / (2 * 512))) ^ 7 / (Nat.factorial 7 : ℝ)) * Complex.exp (2 * π * I * (k : ℂ) * (r : ℂ) / ((2048 : ℕ) : ℂ))).re| ≤ ((200436457 : ℝ) / 10000000000000000000) := by
  have hch_bd := ch2048_bd; simp only [Bool.and_eq_true] at hch_bd
  rcases hch_bd with ⟨⟨⟨hcrp_b, hcrm_b⟩, hcip_b⟩, hcim_b⟩
  have ha_c := ft_A_4_a_7; simp only [Bool.and_eq_true] at ha_c
  rcases ha_c with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hup_b, hum_b⟩, harp_b⟩, harm_b⟩, haip_b⟩, haim_b⟩, _⟩, _⟩, hmr⟩, hmi⟩
  have hmrw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 881 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 4 0 881 _ _ _ _ _ _ hmr k (by omega) (by omega))
  have hmiw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 881 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 4 0 881 _ _ _ _ _ _ hmi k (by omega) (by omega))
  have ha_s := mul_real_chirp_sound hmrw hmiw ft_A_4_u_snd_7 (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hup_b hum_b (ft_A_4_u_snd_7 k hk)) (fun k hk => ch2048_sound k (by omega)) (fun k _ => by rw [show π * I * ((k : ℂ) ^ 2) / 2048 = (((π * ((k : ℝ) ^ 2) / 2048 : ℝ) : ℂ)) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]) (by positivity) (by positivity)
  have hL1p : ∑ k ∈ range 881, |SG4.cR k * (2 * π * SG4.sR k * (1 / (2 * 512))) ^ 7 / (Nat.factorial 7 : ℝ)| ≤ ((37590165493996214 : ℝ) / 2 ^ 48) * (2 * π * (880 / 4) * (1 / (2 * 512))) ^ 7 / (Nat.factorial 7 : ℝ) := by
    calc _ ≤ ∑ k ∈ range 881, |SG4.cR k| * ((2 * π * (880 / 4) * (1 / (2 * 512))) ^ 7 / (Nat.factorial 7 : ℝ)) := Finset.sum_le_sum fun k hk => by
          have hsr0 : 0 ≤ SG4.sR k := by unfold SGroup.sR; positivity
          rw [abs_div, abs_mul, abs_pow, abs_of_nonneg (a := 2 * π * SG4.sR k * (1 / (2 * 512))) (by positivity), abs_of_pos (a := (Nat.factorial 7 : ℝ)) (Nat.cast_pos.mpr (Nat.factorial_pos 7)), mul_div_assoc]
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 7) (by positivity)) (abs_nonneg _)
          have hsk : SG4.sR k ≤ (880 : ℝ) / 4 := by simp only [SG4, SGroup.sR, Nat.zero_add]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by have := Finset.mem_range.mp hk; omega : k ≤ 880)) (by positivity)
          have : 0 ≤ π := pi_pos.le; nlinarith only [hsk, this]
      _ = (∑ k ∈ range 881, |SG4.cR k|) * _ := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right SG4_l1 (by positivity)
  have hbt := bluestein_cert_sound (K := 881) (M := 2048) (shift := 880) (lenOut := 2048) (B := 65) (tol := 680564733841876926926749214863536422912) (cs := 256) (chunks := 8) (p := 7) (by omega) (by omega) rfl (by omega) (by norm_num) (by norm_num) (by norm_num) (fun k _ => cb_lane (by omega) (by norm_num) harp_b k) (fun k _ => cb_lane (by omega) (by norm_num) harm_b k) (fun k _ => cb_lane (by omega) (by norm_num) haip_b k) (fun k _ => cb_lane (by omega) (by norm_num) haim_b k) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrp_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrm_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcip_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcim_b d) (Nat.pow_le_pow_right (by omega) (by omega))) ha_s hL1p (fun d hd => ch2048_sound d (by omega)) (fun r hr => by rw [rotChirp_mod4 7]; exact norm_rotChirp_3 (ch2048_sound r (by omega))) (by positivity) (by positivity) ft_A_4_conv_7
  have hpi := pi_bounds
  have hpow : (2 * π * (880 / 4) * (1 / (2 * 512))) ^ 7 ≤ (2 * (3141593 / 1000000) * (880 / 4) * (1 / (2 * 512))) ^ 7 := pow_le_pow_left₀ (by positivity) (by linarith only [hpi.2]) 7
  intro r hr; refine (hbt r hr).trans ?_
  norm_num [Nat.factorial] at hpow ⊢; linarith only [hpow]
private lemma ft_A_4_u_snd_8 : ∀ k < 881, |(laneInt 80 ft_A_4_up_8 ft_A_4_um_8 k : ℝ) / 2 ^ 64 - SG4.cR k * (2 * π * SG4.sR k * (1 / (2 * 512))) ^ 8 / (Nat.factorial 8 : ℝ)| ≤ ((6975857 : ℝ) / 15625000000000000000000000) := fun k hk => by
  have hap := ft_A_4_a_7; simp only [Bool.and_eq_true] at hap
  have hchk := checkEserStream_of_forall 80 64 8 92233720368547758080 28296951008113761 0 0 0 881 0 0 0 ft_A_4_up_7 ft_A_4_um_7 ft_A_4_up_8 ft_A_4_um_8 (fun r hr => by simpa using checkEserChk_sound 256 80 64 8 92233720368547758080 28296951008113761 0 0 0 4 0 881 0 0 0 _ _ _ _ ft_A_4_u_8 r (by omega) (by omega))
  have hm := mul_idx_scale_sound (by omega : 0 < 8) hchk ft_A_4_alu (u := fun r => SG4.cR r * (2 * π * SG4.sR r * (1 / (2 * 512))) ^ 7 / (Nat.factorial 7 : ℝ)) (δu := ((115350539 : ℝ) / 50000000000000000000000000)) (Mu := (2 : ℝ) ^ 52 / 2 ^ 64 + ((115350539 : ℝ) / 50000000000000000000000000)) ft_A_4_u_snd_7 (fun r hr => abs_exact_le_of_cb (by omega) (by norm_num) hap.1.1.1.1.1.1.1.1.1 hap.1.1.1.1.1.1.1.1.2 (ft_A_4_u_snd_7 r hr)) (by positivity) (by positivity) k hk
  rw [show SG4.cR k * (2 * π * SG4.sR k * (1 / (2 * 512))) ^ 8 / (Nat.factorial 8 : ℝ) = ((0 + (k : ℤ) : ℤ) : ℝ) * (2 * π * (1 / (2 * 512)) / 4) * (SG4.cR k * (2 * π * SG4.sR k * (1 / (2 * 512))) ^ 7 / (Nat.factorial 7 : ℝ)) / (8 : ℕ) by simp only [SG4, SGroup.sR, Nat.zero_add, Nat.factorial_succ, pow_succ]; push_cast; ring]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
  have hkR : (k : ℝ) ≤ 880 := by exact_mod_cast (by omega : k ≤ 880)
  norm_num; linarith only [hkR]
private lemma ft_A_4_T_8 : ∀ r < 2048, |(laneInt 80 ft_A_4_Tp_8 ft_A_4_Tm_8 r : ℝ) / 2 ^ 64 - (∑ k ∈ range 881, I ^ 8 * Complex.ofReal (SG4.cR k * (2 * π * SG4.sR k * (1 / (2 * 512))) ^ 8 / (Nat.factorial 8 : ℝ)) * Complex.exp (2 * π * I * (k : ℂ) * (r : ℂ) / ((2048 : ℕ) : ℂ))).re| ≤ ((196147417 : ℝ) / 50000000000000000000) := by
  have hch_bd := ch2048_bd; simp only [Bool.and_eq_true] at hch_bd
  rcases hch_bd with ⟨⟨⟨hcrp_b, hcrm_b⟩, hcip_b⟩, hcim_b⟩
  have ha_c := ft_A_4_a_8; simp only [Bool.and_eq_true] at ha_c
  rcases ha_c with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hup_b, hum_b⟩, harp_b⟩, harm_b⟩, haip_b⟩, haim_b⟩, _⟩, _⟩, hmr⟩, hmi⟩
  have hmrw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 881 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 4 0 881 _ _ _ _ _ _ hmr k (by omega) (by omega))
  have hmiw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 881 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 4 0 881 _ _ _ _ _ _ hmi k (by omega) (by omega))
  have ha_s := mul_real_chirp_sound hmrw hmiw ft_A_4_u_snd_8 (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hup_b hum_b (ft_A_4_u_snd_8 k hk)) (fun k hk => ch2048_sound k (by omega)) (fun k _ => by rw [show π * I * ((k : ℂ) ^ 2) / 2048 = (((π * ((k : ℝ) ^ 2) / 2048 : ℝ) : ℂ)) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]) (by positivity) (by positivity)
  have hL1p : ∑ k ∈ range 881, |SG4.cR k * (2 * π * SG4.sR k * (1 / (2 * 512))) ^ 8 / (Nat.factorial 8 : ℝ)| ≤ ((37590165493996214 : ℝ) / 2 ^ 48) * (2 * π * (880 / 4) * (1 / (2 * 512))) ^ 8 / (Nat.factorial 8 : ℝ) := by
    calc _ ≤ ∑ k ∈ range 881, |SG4.cR k| * ((2 * π * (880 / 4) * (1 / (2 * 512))) ^ 8 / (Nat.factorial 8 : ℝ)) := Finset.sum_le_sum fun k hk => by
          have hsr0 : 0 ≤ SG4.sR k := by unfold SGroup.sR; positivity
          rw [abs_div, abs_mul, abs_pow, abs_of_nonneg (a := 2 * π * SG4.sR k * (1 / (2 * 512))) (by positivity), abs_of_pos (a := (Nat.factorial 8 : ℝ)) (Nat.cast_pos.mpr (Nat.factorial_pos 8)), mul_div_assoc]
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 8) (by positivity)) (abs_nonneg _)
          have hsk : SG4.sR k ≤ (880 : ℝ) / 4 := by simp only [SG4, SGroup.sR, Nat.zero_add]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by have := Finset.mem_range.mp hk; omega : k ≤ 880)) (by positivity)
          have : 0 ≤ π := pi_pos.le; nlinarith only [hsk, this]
      _ = (∑ k ∈ range 881, |SG4.cR k|) * _ := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right SG4_l1 (by positivity)
  have hbt := bluestein_cert_sound (K := 881) (M := 2048) (shift := 880) (lenOut := 2048) (B := 65) (tol := 680564733841876926926749214863536422912) (cs := 256) (chunks := 8) (p := 8) (by omega) (by omega) rfl (by omega) (by norm_num) (by norm_num) (by norm_num) (fun k _ => cb_lane (by omega) (by norm_num) harp_b k) (fun k _ => cb_lane (by omega) (by norm_num) harm_b k) (fun k _ => cb_lane (by omega) (by norm_num) haip_b k) (fun k _ => cb_lane (by omega) (by norm_num) haim_b k) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrp_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrm_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcip_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcim_b d) (Nat.pow_le_pow_right (by omega) (by omega))) ha_s hL1p (fun d hd => ch2048_sound d (by omega)) (fun r hr => by rw [rotChirp_mod4 8]; exact norm_rotChirp_0 (ch2048_sound r (by omega))) (by positivity) (by positivity) ft_A_4_conv_8
  have hpi := pi_bounds
  have hpow : (2 * π * (880 / 4) * (1 / (2 * 512))) ^ 8 ≤ (2 * (3141593 / 1000000) * (880 / 4) * (1 / (2 * 512))) ^ 8 := pow_le_pow_left₀ (by positivity) (by linarith only [hpi.2]) 8
  intro r hr; refine (hbt r hr).trans ?_
  norm_num [Nat.factorial] at hpow ⊢; linarith only [hpow]
private lemma ft_A_4_u_snd_9 : ∀ k < 881, |(laneInt 80 ft_A_4_up_9 ft_A_4_um_9 k : ℝ) / 2 ^ 64 - SG4.cR k * (2 * π * SG4.sR k * (1 / (2 * 512))) ^ 9 / (Nat.factorial 9 : ℝ)| ≤ ((21655961 : ℝ) / 200000000000000000000000000) := fun k hk => by
  have hap := ft_A_4_a_8; simp only [Bool.and_eq_true] at hap
  have hchk := checkEserStream_of_forall 80 64 9 110680464442257309696 28296951008113761 0 0 0 881 0 0 0 ft_A_4_up_8 ft_A_4_um_8 ft_A_4_up_9 ft_A_4_um_9 (fun r hr => by simpa using checkEserChk_sound 256 80 64 9 110680464442257309696 28296951008113761 0 0 0 4 0 881 0 0 0 _ _ _ _ ft_A_4_u_9 r (by omega) (by omega))
  have hm := mul_idx_scale_sound (by omega : 0 < 9) hchk ft_A_4_alu (u := fun r => SG4.cR r * (2 * π * SG4.sR r * (1 / (2 * 512))) ^ 8 / (Nat.factorial 8 : ℝ)) (δu := ((6975857 : ℝ) / 15625000000000000000000000)) (Mu := (2 : ℝ) ^ 50 / 2 ^ 64 + ((6975857 : ℝ) / 15625000000000000000000000)) ft_A_4_u_snd_8 (fun r hr => abs_exact_le_of_cb (by omega) (by norm_num) hap.1.1.1.1.1.1.1.1.1 hap.1.1.1.1.1.1.1.1.2 (ft_A_4_u_snd_8 r hr)) (by positivity) (by positivity) k hk
  rw [show SG4.cR k * (2 * π * SG4.sR k * (1 / (2 * 512))) ^ 9 / (Nat.factorial 9 : ℝ) = ((0 + (k : ℤ) : ℤ) : ℝ) * (2 * π * (1 / (2 * 512)) / 4) * (SG4.cR k * (2 * π * SG4.sR k * (1 / (2 * 512))) ^ 8 / (Nat.factorial 8 : ℝ)) / (9 : ℕ) by simp only [SG4, SGroup.sR, Nat.zero_add, Nat.factorial_succ, pow_succ]; push_cast; ring]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
  have hkR : (k : ℝ) ≤ 880 := by exact_mod_cast (by omega : k ≤ 880)
  norm_num; linarith only [hkR]
private lemma ft_A_4_T_9 : ∀ r < 2048, |(laneInt 80 ft_A_4_Tp_9 ft_A_4_Tm_9 r : ℝ) / 2 ^ 64 - (∑ k ∈ range 881, I ^ 9 * Complex.ofReal (SG4.cR k * (2 * π * SG4.sR k * (1 / (2 * 512))) ^ 9 / (Nat.factorial 9 : ℝ)) * Complex.exp (2 * π * I * (k : ℂ) * (r : ℂ) / ((2048 : ℕ) : ℂ))).re| ≤ ((17094911 : ℝ) / 31250000000000000000) := by
  have hch_bd := ch2048_bd; simp only [Bool.and_eq_true] at hch_bd
  rcases hch_bd with ⟨⟨⟨hcrp_b, hcrm_b⟩, hcip_b⟩, hcim_b⟩
  have ha_c := ft_A_4_a_9; simp only [Bool.and_eq_true] at ha_c
  rcases ha_c with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hup_b, hum_b⟩, harp_b⟩, harm_b⟩, haip_b⟩, haim_b⟩, _⟩, _⟩, hmr⟩, hmi⟩
  have hmrw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 881 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 4 0 881 _ _ _ _ _ _ hmr k (by omega) (by omega))
  have hmiw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 881 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 4 0 881 _ _ _ _ _ _ hmi k (by omega) (by omega))
  have ha_s := mul_real_chirp_sound hmrw hmiw ft_A_4_u_snd_9 (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hup_b hum_b (ft_A_4_u_snd_9 k hk)) (fun k hk => ch2048_sound k (by omega)) (fun k _ => by rw [show π * I * ((k : ℂ) ^ 2) / 2048 = (((π * ((k : ℝ) ^ 2) / 2048 : ℝ) : ℂ)) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]) (by positivity) (by positivity)
  have hL1p : ∑ k ∈ range 881, |SG4.cR k * (2 * π * SG4.sR k * (1 / (2 * 512))) ^ 9 / (Nat.factorial 9 : ℝ)| ≤ ((37590165493996214 : ℝ) / 2 ^ 48) * (2 * π * (880 / 4) * (1 / (2 * 512))) ^ 9 / (Nat.factorial 9 : ℝ) := by
    calc _ ≤ ∑ k ∈ range 881, |SG4.cR k| * ((2 * π * (880 / 4) * (1 / (2 * 512))) ^ 9 / (Nat.factorial 9 : ℝ)) := Finset.sum_le_sum fun k hk => by
          have hsr0 : 0 ≤ SG4.sR k := by unfold SGroup.sR; positivity
          rw [abs_div, abs_mul, abs_pow, abs_of_nonneg (a := 2 * π * SG4.sR k * (1 / (2 * 512))) (by positivity), abs_of_pos (a := (Nat.factorial 9 : ℝ)) (Nat.cast_pos.mpr (Nat.factorial_pos 9)), mul_div_assoc]
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 9) (by positivity)) (abs_nonneg _)
          have hsk : SG4.sR k ≤ (880 : ℝ) / 4 := by simp only [SG4, SGroup.sR, Nat.zero_add]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by have := Finset.mem_range.mp hk; omega : k ≤ 880)) (by positivity)
          have : 0 ≤ π := pi_pos.le; nlinarith only [hsk, this]
      _ = (∑ k ∈ range 881, |SG4.cR k|) * _ := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right SG4_l1 (by positivity)
  have hbt := bluestein_cert_sound (K := 881) (M := 2048) (shift := 880) (lenOut := 2048) (B := 65) (tol := 680564733841876926926749214863536422912) (cs := 256) (chunks := 8) (p := 9) (by omega) (by omega) rfl (by omega) (by norm_num) (by norm_num) (by norm_num) (fun k _ => cb_lane (by omega) (by norm_num) harp_b k) (fun k _ => cb_lane (by omega) (by norm_num) harm_b k) (fun k _ => cb_lane (by omega) (by norm_num) haip_b k) (fun k _ => cb_lane (by omega) (by norm_num) haim_b k) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrp_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrm_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcip_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcim_b d) (Nat.pow_le_pow_right (by omega) (by omega))) ha_s hL1p (fun d hd => ch2048_sound d (by omega)) (fun r hr => by rw [rotChirp_mod4 9]; exact norm_rotChirp_1 (ch2048_sound r (by omega))) (by positivity) (by positivity) ft_A_4_conv_9
  have hpi := pi_bounds
  have hpow : (2 * π * (880 / 4) * (1 / (2 * 512))) ^ 9 ≤ (2 * (3141593 / 1000000) * (880 / 4) * (1 / (2 * 512))) ^ 9 := pow_le_pow_left₀ (by positivity) (by linarith only [hpi.2]) 9
  intro r hr; refine (hbt r hr).trans ?_
  norm_num [Nat.factorial] at hpow ⊢; linarith only [hpow]
private lemma ft_A_4_u_snd_10 : ∀ k < 881, |(laneInt 80 ft_A_4_up_10 ft_A_4_um_10 k : ℝ) / 2 ^ 64 - SG4.cR k * (2 * π * SG4.sR k * (1 / (2 * 512))) ^ 10 / (Nat.factorial 10 : ℝ)| ≤ ((477251247 : ℝ) / 10000000000000000000000000000) := fun k hk => by
  have hap := ft_A_4_a_9; simp only [Bool.and_eq_true] at hap
  have hchk := checkEserStream_of_forall 80 64 10 110680464442257309696 28296951008113761 0 0 0 881 0 0 0 ft_A_4_up_9 ft_A_4_um_9 ft_A_4_up_10 ft_A_4_um_10 (fun r hr => by simpa using checkEserChk_sound 256 80 64 10 110680464442257309696 28296951008113761 0 0 0 4 0 881 0 0 0 _ _ _ _ ft_A_4_u_10 r (by omega) (by omega))
  have hm := mul_idx_scale_sound (by omega : 0 < 10) hchk ft_A_4_alu (u := fun r => SG4.cR r * (2 * π * SG4.sR r * (1 / (2 * 512))) ^ 9 / (Nat.factorial 9 : ℝ)) (δu := ((21655961 : ℝ) / 200000000000000000000000000)) (Mu := (2 : ℝ) ^ 47 / 2 ^ 64 + ((21655961 : ℝ) / 200000000000000000000000000)) ft_A_4_u_snd_9 (fun r hr => abs_exact_le_of_cb (by omega) (by norm_num) hap.1.1.1.1.1.1.1.1.1 hap.1.1.1.1.1.1.1.1.2 (ft_A_4_u_snd_9 r hr)) (by positivity) (by positivity) k hk
  rw [show SG4.cR k * (2 * π * SG4.sR k * (1 / (2 * 512))) ^ 10 / (Nat.factorial 10 : ℝ) = ((0 + (k : ℤ) : ℤ) : ℝ) * (2 * π * (1 / (2 * 512)) / 4) * (SG4.cR k * (2 * π * SG4.sR k * (1 / (2 * 512))) ^ 9 / (Nat.factorial 9 : ℝ)) / (10 : ℕ) by simp only [SG4, SGroup.sR, Nat.zero_add, Nat.factorial_succ, pow_succ]; push_cast; ring]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
  have hkR : (k : ℝ) ≤ 880 := by exact_mod_cast (by omega : k ≤ 880)
  norm_num; linarith only [hkR]
private lemma ft_A_4_T_10 : ∀ r < 2048, |(laneInt 80 ft_A_4_Tp_10 ft_A_4_Tm_10 r : ℝ) / 2 ^ 64 - (∑ k ∈ range 881, I ^ 10 * Complex.ofReal (SG4.cR k * (2 * π * SG4.sR k * (1 / (2 * 512))) ^ 10 / (Nat.factorial 10 : ℝ)) * Complex.exp (2 * π * I * (k : ℂ) * (r : ℂ) / ((2048 : ℕ) : ℂ))).re| ≤ ((719622607 : ℝ) / 10000000000000000000000) := by
  have hch_bd := ch2048_bd; simp only [Bool.and_eq_true] at hch_bd
  rcases hch_bd with ⟨⟨⟨hcrp_b, hcrm_b⟩, hcip_b⟩, hcim_b⟩
  have ha_c := ft_A_4_a_10; simp only [Bool.and_eq_true] at ha_c
  rcases ha_c with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hup_b, hum_b⟩, harp_b⟩, harm_b⟩, haip_b⟩, haim_b⟩, _⟩, _⟩, hmr⟩, hmi⟩
  have hmrw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 881 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 4 0 881 _ _ _ _ _ _ hmr k (by omega) (by omega))
  have hmiw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 881 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 4 0 881 _ _ _ _ _ _ hmi k (by omega) (by omega))
  have ha_s := mul_real_chirp_sound hmrw hmiw ft_A_4_u_snd_10 (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hup_b hum_b (ft_A_4_u_snd_10 k hk)) (fun k hk => ch2048_sound k (by omega)) (fun k _ => by rw [show π * I * ((k : ℂ) ^ 2) / 2048 = (((π * ((k : ℝ) ^ 2) / 2048 : ℝ) : ℂ)) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]) (by positivity) (by positivity)
  have hL1p : ∑ k ∈ range 881, |SG4.cR k * (2 * π * SG4.sR k * (1 / (2 * 512))) ^ 10 / (Nat.factorial 10 : ℝ)| ≤ ((37590165493996214 : ℝ) / 2 ^ 48) * (2 * π * (880 / 4) * (1 / (2 * 512))) ^ 10 / (Nat.factorial 10 : ℝ) := by
    calc _ ≤ ∑ k ∈ range 881, |SG4.cR k| * ((2 * π * (880 / 4) * (1 / (2 * 512))) ^ 10 / (Nat.factorial 10 : ℝ)) := Finset.sum_le_sum fun k hk => by
          have hsr0 : 0 ≤ SG4.sR k := by unfold SGroup.sR; positivity
          rw [abs_div, abs_mul, abs_pow, abs_of_nonneg (a := 2 * π * SG4.sR k * (1 / (2 * 512))) (by positivity), abs_of_pos (a := (Nat.factorial 10 : ℝ)) (Nat.cast_pos.mpr (Nat.factorial_pos 10)), mul_div_assoc]
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 10) (by positivity)) (abs_nonneg _)
          have hsk : SG4.sR k ≤ (880 : ℝ) / 4 := by simp only [SG4, SGroup.sR, Nat.zero_add]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by have := Finset.mem_range.mp hk; omega : k ≤ 880)) (by positivity)
          have : 0 ≤ π := pi_pos.le; nlinarith only [hsk, this]
      _ = (∑ k ∈ range 881, |SG4.cR k|) * _ := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right SG4_l1 (by positivity)
  have hbt := bluestein_cert_sound (K := 881) (M := 2048) (shift := 880) (lenOut := 2048) (B := 65) (tol := 680564733841876926926749214863536422912) (cs := 256) (chunks := 8) (p := 10) (by omega) (by omega) rfl (by omega) (by norm_num) (by norm_num) (by norm_num) (fun k _ => cb_lane (by omega) (by norm_num) harp_b k) (fun k _ => cb_lane (by omega) (by norm_num) harm_b k) (fun k _ => cb_lane (by omega) (by norm_num) haip_b k) (fun k _ => cb_lane (by omega) (by norm_num) haim_b k) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrp_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrm_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcip_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcim_b d) (Nat.pow_le_pow_right (by omega) (by omega))) ha_s hL1p (fun d hd => ch2048_sound d (by omega)) (fun r hr => by rw [rotChirp_mod4 10]; exact norm_rotChirp_2 (ch2048_sound r (by omega))) (by positivity) (by positivity) ft_A_4_conv_10
  have hpi := pi_bounds
  have hpow : (2 * π * (880 / 4) * (1 / (2 * 512))) ^ 10 ≤ (2 * (3141593 / 1000000) * (880 / 4) * (1 / (2 * 512))) ^ 10 := pow_le_pow_left₀ (by positivity) (by linarith only [hpi.2]) 10
  intro r hr; refine (hbt r hr).trans ?_
  norm_num [Nat.factorial] at hpow ⊢; linarith only [hpow]
private lemma ft_A_4_u_snd_11 : ∀ k < 881, |(laneInt 80 ft_A_4_up_11 ft_A_4_um_11 k : ℝ) / 2 ^ 64 - SG4.cR k * (2 * π * SG4.sR k * (1 / (2 * 512))) ^ 11 / (Nat.factorial 11 : ℝ)| ≤ ((404202703 : ℝ) / 10000000000000000000000000000) := fun k hk => by
  have hap := ft_A_4_a_10; simp only [Bool.and_eq_true] at hap
  have hchk := checkEserStream_of_forall 80 64 11 129127208515966861312 28296951008113761 0 0 0 881 0 0 0 ft_A_4_up_10 ft_A_4_um_10 ft_A_4_up_11 ft_A_4_um_11 (fun r hr => by simpa using checkEserChk_sound 256 80 64 11 129127208515966861312 28296951008113761 0 0 0 4 0 881 0 0 0 _ _ _ _ ft_A_4_u_11 r (by omega) (by omega))
  have hm := mul_idx_scale_sound (by omega : 0 < 11) hchk ft_A_4_alu (u := fun r => SG4.cR r * (2 * π * SG4.sR r * (1 / (2 * 512))) ^ 10 / (Nat.factorial 10 : ℝ)) (δu := ((477251247 : ℝ) / 10000000000000000000000000000)) (Mu := (2 : ℝ) ^ 44 / 2 ^ 64 + ((477251247 : ℝ) / 10000000000000000000000000000)) ft_A_4_u_snd_10 (fun r hr => abs_exact_le_of_cb (by omega) (by norm_num) hap.1.1.1.1.1.1.1.1.1 hap.1.1.1.1.1.1.1.1.2 (ft_A_4_u_snd_10 r hr)) (by positivity) (by positivity) k hk
  rw [show SG4.cR k * (2 * π * SG4.sR k * (1 / (2 * 512))) ^ 11 / (Nat.factorial 11 : ℝ) = ((0 + (k : ℤ) : ℤ) : ℝ) * (2 * π * (1 / (2 * 512)) / 4) * (SG4.cR k * (2 * π * SG4.sR k * (1 / (2 * 512))) ^ 10 / (Nat.factorial 10 : ℝ)) / (11 : ℕ) by simp only [SG4, SGroup.sR, Nat.zero_add, Nat.factorial_succ, pow_succ]; push_cast; ring]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
  have hkR : (k : ℝ) ≤ 880 := by exact_mod_cast (by omega : k ≤ 880)
  norm_num; linarith only [hkR]
private lemma ft_A_4_T_11 : ∀ r < 2048, |(laneInt 80 ft_A_4_Tp_11 ft_A_4_Tm_11 r : ℝ) / 2 ^ 64 - (∑ k ∈ range 881, I ^ 11 * Complex.ofReal (SG4.cR k * (2 * π * SG4.sR k * (1 / (2 * 512))) ^ 11 / (Nat.factorial 11 : ℝ)) * Complex.exp (2 * π * I * (k : ℂ) * (r : ℂ) / ((2048 : ℕ) : ℂ))).re| ≤ ((454426397 : ℝ) / 50000000000000000000000) := by
  have hch_bd := ch2048_bd; simp only [Bool.and_eq_true] at hch_bd
  rcases hch_bd with ⟨⟨⟨hcrp_b, hcrm_b⟩, hcip_b⟩, hcim_b⟩
  have ha_c := ft_A_4_a_11; simp only [Bool.and_eq_true] at ha_c
  rcases ha_c with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hup_b, hum_b⟩, harp_b⟩, harm_b⟩, haip_b⟩, haim_b⟩, _⟩, _⟩, hmr⟩, hmi⟩
  have hmrw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 881 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 4 0 881 _ _ _ _ _ _ hmr k (by omega) (by omega))
  have hmiw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 881 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 4 0 881 _ _ _ _ _ _ hmi k (by omega) (by omega))
  have ha_s := mul_real_chirp_sound hmrw hmiw ft_A_4_u_snd_11 (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hup_b hum_b (ft_A_4_u_snd_11 k hk)) (fun k hk => ch2048_sound k (by omega)) (fun k _ => by rw [show π * I * ((k : ℂ) ^ 2) / 2048 = (((π * ((k : ℝ) ^ 2) / 2048 : ℝ) : ℂ)) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]) (by positivity) (by positivity)
  have hL1p : ∑ k ∈ range 881, |SG4.cR k * (2 * π * SG4.sR k * (1 / (2 * 512))) ^ 11 / (Nat.factorial 11 : ℝ)| ≤ ((37590165493996214 : ℝ) / 2 ^ 48) * (2 * π * (880 / 4) * (1 / (2 * 512))) ^ 11 / (Nat.factorial 11 : ℝ) := by
    calc _ ≤ ∑ k ∈ range 881, |SG4.cR k| * ((2 * π * (880 / 4) * (1 / (2 * 512))) ^ 11 / (Nat.factorial 11 : ℝ)) := Finset.sum_le_sum fun k hk => by
          have hsr0 : 0 ≤ SG4.sR k := by unfold SGroup.sR; positivity
          rw [abs_div, abs_mul, abs_pow, abs_of_nonneg (a := 2 * π * SG4.sR k * (1 / (2 * 512))) (by positivity), abs_of_pos (a := (Nat.factorial 11 : ℝ)) (Nat.cast_pos.mpr (Nat.factorial_pos 11)), mul_div_assoc]
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 11) (by positivity)) (abs_nonneg _)
          have hsk : SG4.sR k ≤ (880 : ℝ) / 4 := by simp only [SG4, SGroup.sR, Nat.zero_add]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by have := Finset.mem_range.mp hk; omega : k ≤ 880)) (by positivity)
          have : 0 ≤ π := pi_pos.le; nlinarith only [hsk, this]
      _ = (∑ k ∈ range 881, |SG4.cR k|) * _ := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right SG4_l1 (by positivity)
  have hbt := bluestein_cert_sound (K := 881) (M := 2048) (shift := 880) (lenOut := 2048) (B := 65) (tol := 680564733841876926926749214863536422912) (cs := 256) (chunks := 8) (p := 11) (by omega) (by omega) rfl (by omega) (by norm_num) (by norm_num) (by norm_num) (fun k _ => cb_lane (by omega) (by norm_num) harp_b k) (fun k _ => cb_lane (by omega) (by norm_num) harm_b k) (fun k _ => cb_lane (by omega) (by norm_num) haip_b k) (fun k _ => cb_lane (by omega) (by norm_num) haim_b k) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrp_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrm_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcip_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcim_b d) (Nat.pow_le_pow_right (by omega) (by omega))) ha_s hL1p (fun d hd => ch2048_sound d (by omega)) (fun r hr => by rw [rotChirp_mod4 11]; exact norm_rotChirp_3 (ch2048_sound r (by omega))) (by positivity) (by positivity) ft_A_4_conv_11
  have hpi := pi_bounds
  have hpow : (2 * π * (880 / 4) * (1 / (2 * 512))) ^ 11 ≤ (2 * (3141593 / 1000000) * (880 / 4) * (1 / (2 * 512))) ^ 11 := pow_le_pow_left₀ (by positivity) (by linarith only [hpi.2]) 11
  intro r hr; refine (hbt r hr).trans ?_
  norm_num [Nat.factorial] at hpow ⊢; linarith only [hpow]
private lemma ft_A_4_u_snd_12 : ∀ k < 881, |(laneInt 80 ft_A_4_up_12 ft_A_4_um_12 k : ℝ) / 2 ^ 64 - SG4.cR k * (2 * π * SG4.sR k * (1 / (2 * 512))) ^ 12 / (Nat.factorial 12 : ℝ)| ≤ ((361770999 : ℝ) / 10000000000000000000000000000) := fun k hk => by
  have hap := ft_A_4_a_11; simp only [Bool.and_eq_true] at hap
  have hchk := checkEserStream_of_forall 80 64 12 129127208515966861312 28296951008113761 0 0 0 881 0 0 0 ft_A_4_up_11 ft_A_4_um_11 ft_A_4_up_12 ft_A_4_um_12 (fun r hr => by simpa using checkEserChk_sound 256 80 64 12 129127208515966861312 28296951008113761 0 0 0 4 0 881 0 0 0 _ _ _ _ ft_A_4_u_12 r (by omega) (by omega))
  have hm := mul_idx_scale_sound (by omega : 0 < 12) hchk ft_A_4_alu (u := fun r => SG4.cR r * (2 * π * SG4.sR r * (1 / (2 * 512))) ^ 11 / (Nat.factorial 11 : ℝ)) (δu := ((404202703 : ℝ) / 10000000000000000000000000000)) (Mu := (2 : ℝ) ^ 41 / 2 ^ 64 + ((404202703 : ℝ) / 10000000000000000000000000000)) ft_A_4_u_snd_11 (fun r hr => abs_exact_le_of_cb (by omega) (by norm_num) hap.1.1.1.1.1.1.1.1.1 hap.1.1.1.1.1.1.1.1.2 (ft_A_4_u_snd_11 r hr)) (by positivity) (by positivity) k hk
  rw [show SG4.cR k * (2 * π * SG4.sR k * (1 / (2 * 512))) ^ 12 / (Nat.factorial 12 : ℝ) = ((0 + (k : ℤ) : ℤ) : ℝ) * (2 * π * (1 / (2 * 512)) / 4) * (SG4.cR k * (2 * π * SG4.sR k * (1 / (2 * 512))) ^ 11 / (Nat.factorial 11 : ℝ)) / (12 : ℕ) by simp only [SG4, SGroup.sR, Nat.zero_add, Nat.factorial_succ, pow_succ]; push_cast; ring]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
  have hkR : (k : ℝ) ≤ 880 := by exact_mod_cast (by omega : k ≤ 880)
  norm_num; linarith only [hkR]
private lemma ft_A_4_T_12 : ∀ r < 2048, |(laneInt 80 ft_A_4_Tp_12 ft_A_4_Tm_12 r : ℝ) / 2 ^ 64 - (∑ k ∈ range 881, I ^ 12 * Complex.ofReal (SG4.cR k * (2 * π * SG4.sR k * (1 / (2 * 512))) ^ 12 / (Nat.factorial 12 : ℝ)) * Complex.exp (2 * π * I * (k : ℂ) * (r : ℂ) / ((2048 : ℕ) : ℂ))).re| ≤ ((126052621 : ℝ) / 100000000000000000000000) := by
  have hch_bd := ch2048_bd; simp only [Bool.and_eq_true] at hch_bd
  rcases hch_bd with ⟨⟨⟨hcrp_b, hcrm_b⟩, hcip_b⟩, hcim_b⟩
  have ha_c := ft_A_4_a_12; simp only [Bool.and_eq_true] at ha_c
  rcases ha_c with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hup_b, hum_b⟩, harp_b⟩, harm_b⟩, haip_b⟩, haim_b⟩, _⟩, _⟩, hmr⟩, hmi⟩
  have hmrw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 881 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 4 0 881 _ _ _ _ _ _ hmr k (by omega) (by omega))
  have hmiw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 881 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 4 0 881 _ _ _ _ _ _ hmi k (by omega) (by omega))
  have ha_s := mul_real_chirp_sound hmrw hmiw ft_A_4_u_snd_12 (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hup_b hum_b (ft_A_4_u_snd_12 k hk)) (fun k hk => ch2048_sound k (by omega)) (fun k _ => by rw [show π * I * ((k : ℂ) ^ 2) / 2048 = (((π * ((k : ℝ) ^ 2) / 2048 : ℝ) : ℂ)) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]) (by positivity) (by positivity)
  have hL1p : ∑ k ∈ range 881, |SG4.cR k * (2 * π * SG4.sR k * (1 / (2 * 512))) ^ 12 / (Nat.factorial 12 : ℝ)| ≤ ((37590165493996214 : ℝ) / 2 ^ 48) * (2 * π * (880 / 4) * (1 / (2 * 512))) ^ 12 / (Nat.factorial 12 : ℝ) := by
    calc _ ≤ ∑ k ∈ range 881, |SG4.cR k| * ((2 * π * (880 / 4) * (1 / (2 * 512))) ^ 12 / (Nat.factorial 12 : ℝ)) := Finset.sum_le_sum fun k hk => by
          have hsr0 : 0 ≤ SG4.sR k := by unfold SGroup.sR; positivity
          rw [abs_div, abs_mul, abs_pow, abs_of_nonneg (a := 2 * π * SG4.sR k * (1 / (2 * 512))) (by positivity), abs_of_pos (a := (Nat.factorial 12 : ℝ)) (Nat.cast_pos.mpr (Nat.factorial_pos 12)), mul_div_assoc]
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 12) (by positivity)) (abs_nonneg _)
          have hsk : SG4.sR k ≤ (880 : ℝ) / 4 := by simp only [SG4, SGroup.sR, Nat.zero_add]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by have := Finset.mem_range.mp hk; omega : k ≤ 880)) (by positivity)
          have : 0 ≤ π := pi_pos.le; nlinarith only [hsk, this]
      _ = (∑ k ∈ range 881, |SG4.cR k|) * _ := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right SG4_l1 (by positivity)
  have hbt := bluestein_cert_sound (K := 881) (M := 2048) (shift := 880) (lenOut := 2048) (B := 65) (tol := 680564733841876926926749214863536422912) (cs := 256) (chunks := 8) (p := 12) (by omega) (by omega) rfl (by omega) (by norm_num) (by norm_num) (by norm_num) (fun k _ => cb_lane (by omega) (by norm_num) harp_b k) (fun k _ => cb_lane (by omega) (by norm_num) harm_b k) (fun k _ => cb_lane (by omega) (by norm_num) haip_b k) (fun k _ => cb_lane (by omega) (by norm_num) haim_b k) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrp_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrm_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcip_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcim_b d) (Nat.pow_le_pow_right (by omega) (by omega))) ha_s hL1p (fun d hd => ch2048_sound d (by omega)) (fun r hr => by rw [rotChirp_mod4 12]; exact norm_rotChirp_0 (ch2048_sound r (by omega))) (by positivity) (by positivity) ft_A_4_conv_12
  have hpi := pi_bounds
  have hpow : (2 * π * (880 / 4) * (1 / (2 * 512))) ^ 12 ≤ (2 * (3141593 / 1000000) * (880 / 4) * (1 / (2 * 512))) ^ 12 := pow_le_pow_left₀ (by positivity) (by linarith only [hpi.2]) 12
  intro r hr; refine (hbt r hr).trans ?_
  norm_num [Nat.factorial] at hpow ⊢; linarith only [hpow]
private lemma ft_A_4_u_snd_13 : ∀ k < 881, |(laneInt 80 ft_A_4_up_13 ft_A_4_um_13 k : ℝ) / 2 ^ 64 - SG4.cR k * (2 * π * SG4.sR k * (1 / (2 * 512))) ^ 13 / (Nat.factorial 13 : ℝ)| ≤ ((23198453 : ℝ) / 625000000000000000000000000) := fun k hk => by
  have hap := ft_A_4_a_12; simp only [Bool.and_eq_true] at hap
  have hchk := checkEserStream_of_forall 80 64 13 147573952589676412928 28296951008113761 0 0 0 881 0 0 0 ft_A_4_up_12 ft_A_4_um_12 ft_A_4_up_13 ft_A_4_um_13 (fun r hr => by simpa using checkEserChk_sound 256 80 64 13 147573952589676412928 28296951008113761 0 0 0 4 0 881 0 0 0 _ _ _ _ ft_A_4_u_13 r (by omega) (by omega))
  have hm := mul_idx_scale_sound (by omega : 0 < 13) hchk ft_A_4_alu (u := fun r => SG4.cR r * (2 * π * SG4.sR r * (1 / (2 * 512))) ^ 12 / (Nat.factorial 12 : ℝ)) (δu := ((361770999 : ℝ) / 10000000000000000000000000000)) (Mu := (2 : ℝ) ^ 38 / 2 ^ 64 + ((361770999 : ℝ) / 10000000000000000000000000000)) ft_A_4_u_snd_12 (fun r hr => abs_exact_le_of_cb (by omega) (by norm_num) hap.1.1.1.1.1.1.1.1.1 hap.1.1.1.1.1.1.1.1.2 (ft_A_4_u_snd_12 r hr)) (by positivity) (by positivity) k hk
  rw [show SG4.cR k * (2 * π * SG4.sR k * (1 / (2 * 512))) ^ 13 / (Nat.factorial 13 : ℝ) = ((0 + (k : ℤ) : ℤ) : ℝ) * (2 * π * (1 / (2 * 512)) / 4) * (SG4.cR k * (2 * π * SG4.sR k * (1 / (2 * 512))) ^ 12 / (Nat.factorial 12 : ℝ)) / (13 : ℕ) by simp only [SG4, SGroup.sR, Nat.zero_add, Nat.factorial_succ, pow_succ]; push_cast; ring]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
  have hkR : (k : ℝ) ≤ 880 := by exact_mod_cast (by omega : k ≤ 880)
  norm_num; linarith only [hkR]
private lemma ft_A_4_T_13 : ∀ r < 2048, |(laneInt 80 ft_A_4_Tp_13 ft_A_4_Tm_13 r : ℝ) / 2 ^ 64 - (∑ k ∈ range 881, I ^ 13 * Complex.ofReal (SG4.cR k * (2 * π * SG4.sR k * (1 / (2 * 512))) ^ 13 / (Nat.factorial 13 : ℝ)) * Complex.exp (2 * π * I * (k : ℂ) * (r : ℂ) / ((2048 : ℕ) : ℂ))).re| ≤ ((340171589 : ℝ) / 1000000000000000000000000) := by
  have hch_bd := ch2048_bd; simp only [Bool.and_eq_true] at hch_bd
  rcases hch_bd with ⟨⟨⟨hcrp_b, hcrm_b⟩, hcip_b⟩, hcim_b⟩
  have ha_c := ft_A_4_a_13; simp only [Bool.and_eq_true] at ha_c
  rcases ha_c with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hup_b, hum_b⟩, harp_b⟩, harm_b⟩, haip_b⟩, haim_b⟩, _⟩, _⟩, hmr⟩, hmi⟩
  have hmrw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 881 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 4 0 881 _ _ _ _ _ _ hmr k (by omega) (by omega))
  have hmiw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 881 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 4 0 881 _ _ _ _ _ _ hmi k (by omega) (by omega))
  have ha_s := mul_real_chirp_sound hmrw hmiw ft_A_4_u_snd_13 (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hup_b hum_b (ft_A_4_u_snd_13 k hk)) (fun k hk => ch2048_sound k (by omega)) (fun k _ => by rw [show π * I * ((k : ℂ) ^ 2) / 2048 = (((π * ((k : ℝ) ^ 2) / 2048 : ℝ) : ℂ)) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]) (by positivity) (by positivity)
  have hL1p : ∑ k ∈ range 881, |SG4.cR k * (2 * π * SG4.sR k * (1 / (2 * 512))) ^ 13 / (Nat.factorial 13 : ℝ)| ≤ ((37590165493996214 : ℝ) / 2 ^ 48) * (2 * π * (880 / 4) * (1 / (2 * 512))) ^ 13 / (Nat.factorial 13 : ℝ) := by
    calc _ ≤ ∑ k ∈ range 881, |SG4.cR k| * ((2 * π * (880 / 4) * (1 / (2 * 512))) ^ 13 / (Nat.factorial 13 : ℝ)) := Finset.sum_le_sum fun k hk => by
          have hsr0 : 0 ≤ SG4.sR k := by unfold SGroup.sR; positivity
          rw [abs_div, abs_mul, abs_pow, abs_of_nonneg (a := 2 * π * SG4.sR k * (1 / (2 * 512))) (by positivity), abs_of_pos (a := (Nat.factorial 13 : ℝ)) (Nat.cast_pos.mpr (Nat.factorial_pos 13)), mul_div_assoc]
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 13) (by positivity)) (abs_nonneg _)
          have hsk : SG4.sR k ≤ (880 : ℝ) / 4 := by simp only [SG4, SGroup.sR, Nat.zero_add]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by have := Finset.mem_range.mp hk; omega : k ≤ 880)) (by positivity)
          have : 0 ≤ π := pi_pos.le; nlinarith only [hsk, this]
      _ = (∑ k ∈ range 881, |SG4.cR k|) * _ := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right SG4_l1 (by positivity)
  have hbt := bluestein_cert_sound (K := 881) (M := 2048) (shift := 880) (lenOut := 2048) (B := 65) (tol := 680564733841876926926749214863536422912) (cs := 256) (chunks := 8) (p := 13) (by omega) (by omega) rfl (by omega) (by norm_num) (by norm_num) (by norm_num) (fun k _ => cb_lane (by omega) (by norm_num) harp_b k) (fun k _ => cb_lane (by omega) (by norm_num) harm_b k) (fun k _ => cb_lane (by omega) (by norm_num) haip_b k) (fun k _ => cb_lane (by omega) (by norm_num) haim_b k) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrp_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrm_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcip_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcim_b d) (Nat.pow_le_pow_right (by omega) (by omega))) ha_s hL1p (fun d hd => ch2048_sound d (by omega)) (fun r hr => by rw [rotChirp_mod4 13]; exact norm_rotChirp_1 (ch2048_sound r (by omega))) (by positivity) (by positivity) ft_A_4_conv_13
  have hpi := pi_bounds
  have hpow : (2 * π * (880 / 4) * (1 / (2 * 512))) ^ 13 ≤ (2 * (3141593 / 1000000) * (880 / 4) * (1 / (2 * 512))) ^ 13 := pow_le_pow_left₀ (by positivity) (by linarith only [hpi.2]) 13
  intro r hr; refine (hbt r hr).trans ?_
  norm_num [Nat.factorial] at hpow ⊢; linarith only [hpow]
private lemma ft_A_4_u_snd_14 : ∀ k < 881, |(laneInt 80 ft_A_4_up_14 ft_A_4_um_14 k : ℝ) / 2 ^ 64 - SG4.cR k * (2 * π * SG4.sR k * (1 / (2 * 512))) ^ 14 / (Nat.factorial 14 : ℝ)| ≤ ((69112479 : ℝ) / 2000000000000000000000000000) := fun k hk => by
  have hap := ft_A_4_a_13; simp only [Bool.and_eq_true] at hap
  have hchk := checkEserStream_of_forall 80 64 14 147573952589676412928 28296951008113761 0 0 0 881 0 0 0 ft_A_4_up_13 ft_A_4_um_13 ft_A_4_up_14 ft_A_4_um_14 (fun r hr => by simpa using checkEserChk_sound 256 80 64 14 147573952589676412928 28296951008113761 0 0 0 4 0 881 0 0 0 _ _ _ _ ft_A_4_u_14 r (by omega) (by omega))
  have hm := mul_idx_scale_sound (by omega : 0 < 14) hchk ft_A_4_alu (u := fun r => SG4.cR r * (2 * π * SG4.sR r * (1 / (2 * 512))) ^ 13 / (Nat.factorial 13 : ℝ)) (δu := ((23198453 : ℝ) / 625000000000000000000000000)) (Mu := (2 : ℝ) ^ 35 / 2 ^ 64 + ((23198453 : ℝ) / 625000000000000000000000000)) ft_A_4_u_snd_13 (fun r hr => abs_exact_le_of_cb (by omega) (by norm_num) hap.1.1.1.1.1.1.1.1.1 hap.1.1.1.1.1.1.1.1.2 (ft_A_4_u_snd_13 r hr)) (by positivity) (by positivity) k hk
  rw [show SG4.cR k * (2 * π * SG4.sR k * (1 / (2 * 512))) ^ 14 / (Nat.factorial 14 : ℝ) = ((0 + (k : ℤ) : ℤ) : ℝ) * (2 * π * (1 / (2 * 512)) / 4) * (SG4.cR k * (2 * π * SG4.sR k * (1 / (2 * 512))) ^ 13 / (Nat.factorial 13 : ℝ)) / (14 : ℕ) by simp only [SG4, SGroup.sR, Nat.zero_add, Nat.factorial_succ, pow_succ]; push_cast; ring]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
  have hkR : (k : ℝ) ≤ 880 := by exact_mod_cast (by omega : k ≤ 880)
  norm_num; linarith only [hkR]
private lemma ft_A_4_T_14 : ∀ r < 2048, |(laneInt 80 ft_A_4_Tp_14 ft_A_4_Tm_14 r : ℝ) / 2 ^ 64 - (∑ k ∈ range 881, I ^ 14 * Complex.ofReal (SG4.cR k * (2 * π * SG4.sR k * (1 / (2 * 512))) ^ 14 / (Nat.factorial 14 : ℝ)) * Complex.exp (2 * π * I * (k : ℂ) * (r : ℂ) / ((2048 : ℕ) : ℂ))).re| ≤ ((115541757 : ℝ) / 500000000000000000000000) := by
  have hch_bd := ch2048_bd; simp only [Bool.and_eq_true] at hch_bd
  rcases hch_bd with ⟨⟨⟨hcrp_b, hcrm_b⟩, hcip_b⟩, hcim_b⟩
  have ha_c := ft_A_4_a_14; simp only [Bool.and_eq_true] at ha_c
  rcases ha_c with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hup_b, hum_b⟩, harp_b⟩, harm_b⟩, haip_b⟩, haim_b⟩, _⟩, _⟩, hmr⟩, hmi⟩
  have hmrw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 881 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 4 0 881 _ _ _ _ _ _ hmr k (by omega) (by omega))
  have hmiw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 881 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 4 0 881 _ _ _ _ _ _ hmi k (by omega) (by omega))
  have ha_s := mul_real_chirp_sound hmrw hmiw ft_A_4_u_snd_14 (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hup_b hum_b (ft_A_4_u_snd_14 k hk)) (fun k hk => ch2048_sound k (by omega)) (fun k _ => by rw [show π * I * ((k : ℂ) ^ 2) / 2048 = (((π * ((k : ℝ) ^ 2) / 2048 : ℝ) : ℂ)) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]) (by positivity) (by positivity)
  have hL1p : ∑ k ∈ range 881, |SG4.cR k * (2 * π * SG4.sR k * (1 / (2 * 512))) ^ 14 / (Nat.factorial 14 : ℝ)| ≤ ((37590165493996214 : ℝ) / 2 ^ 48) * (2 * π * (880 / 4) * (1 / (2 * 512))) ^ 14 / (Nat.factorial 14 : ℝ) := by
    calc _ ≤ ∑ k ∈ range 881, |SG4.cR k| * ((2 * π * (880 / 4) * (1 / (2 * 512))) ^ 14 / (Nat.factorial 14 : ℝ)) := Finset.sum_le_sum fun k hk => by
          have hsr0 : 0 ≤ SG4.sR k := by unfold SGroup.sR; positivity
          rw [abs_div, abs_mul, abs_pow, abs_of_nonneg (a := 2 * π * SG4.sR k * (1 / (2 * 512))) (by positivity), abs_of_pos (a := (Nat.factorial 14 : ℝ)) (Nat.cast_pos.mpr (Nat.factorial_pos 14)), mul_div_assoc]
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 14) (by positivity)) (abs_nonneg _)
          have hsk : SG4.sR k ≤ (880 : ℝ) / 4 := by simp only [SG4, SGroup.sR, Nat.zero_add]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by have := Finset.mem_range.mp hk; omega : k ≤ 880)) (by positivity)
          have : 0 ≤ π := pi_pos.le; nlinarith only [hsk, this]
      _ = (∑ k ∈ range 881, |SG4.cR k|) * _ := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right SG4_l1 (by positivity)
  have hbt := bluestein_cert_sound (K := 881) (M := 2048) (shift := 880) (lenOut := 2048) (B := 65) (tol := 680564733841876926926749214863536422912) (cs := 256) (chunks := 8) (p := 14) (by omega) (by omega) rfl (by omega) (by norm_num) (by norm_num) (by norm_num) (fun k _ => cb_lane (by omega) (by norm_num) harp_b k) (fun k _ => cb_lane (by omega) (by norm_num) harm_b k) (fun k _ => cb_lane (by omega) (by norm_num) haip_b k) (fun k _ => cb_lane (by omega) (by norm_num) haim_b k) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrp_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrm_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcip_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcim_b d) (Nat.pow_le_pow_right (by omega) (by omega))) ha_s hL1p (fun d hd => ch2048_sound d (by omega)) (fun r hr => by rw [rotChirp_mod4 14]; exact norm_rotChirp_2 (ch2048_sound r (by omega))) (by positivity) (by positivity) ft_A_4_conv_14
  have hpi := pi_bounds
  have hpow : (2 * π * (880 / 4) * (1 / (2 * 512))) ^ 14 ≤ (2 * (3141593 / 1000000) * (880 / 4) * (1 / (2 * 512))) ^ 14 := pow_le_pow_left₀ (by positivity) (by linarith only [hpi.2]) 14
  intro r hr; refine (hbt r hr).trans ?_
  norm_num [Nat.factorial] at hpow ⊢; linarith only [hpow]
theorem ft_A_4_sound {j : ℕ} (hj1 : 282 ≤ j) (hj2 : j < 3072) {u : ℝ} (hu : |u| ≤ 1) :
    |SG4.fourier ((j : ℝ) / 512 + u / (2 * 512)) -
      ∑ i ∈ range (14 + 1), (∑ q ∈ range (i + 1),
        (if q < 5 then (laneInt 80 (ev_A_4_EpFn q) (ev_A_4_EmFn q) (j - 282) : ℝ) / 2 ^ 64 else 0) *
        (if i - q < 15 then (laneInt 80 (ft_A_4_TpFn (i - q)) (ft_A_4_TmFn (i - q)) (j % 2048) : ℝ) / 2 ^ 64 else 0)) * u ^ i| ≤ ((1912096753 : ℝ) / 20000000000000000) := by
  have hpi := pi_bounds; have ha0 : 0 < SG4.aR := by norm_num [SG4, SGroup.aR]
  have henv := env_taylor_sound (a := SG4.aR) (η := 1 / (2 * 512)) (A := ((230083 : ℝ) / 25000000)) (B := ((74909 : ℝ) / 100000000000)) (ylo := ((563 : ℝ) / 1024)) (y0 := (j : ℝ) / 512) (mE := 4) (Ep := ev_A_4_EpFn) (Em := ev_A_4_EmFn) (δE := fun q => match q with | 0 => ((286790063 : ℝ) / 10000000000000000000) | 1 => ((266536121 : ℝ) / 1000000000000000000000) | 2 => ((122017 : ℝ) / 97656250000000000000) | 3 => ((2010019 : ℝ) / 500000000000000000000000) | 4 => ((503729049 : ℝ) / 10000000000000000000000000000) | _ => 0) ha0 (by positivity) (by norm_num) (by (have hjR : (282 : ℝ) ≤ j := by exact_mod_cast hj1); linarith only [hjR]) (fun x hx => by (have hjR : (j : ℝ) ≤ 3071 := by exact_mod_cast (by omega : j ≤ 3071)); (have hx0 : 0 ≤ x := by (have hj0R : (282 : ℝ) ≤ j := by exact_mod_cast hj1); linarith only [hx.1, hj0R]); (have hxb : x ≤ (3071 : ℝ) / 512 + 1 / (2 * 512) := by linarith only [hx.2, hjR]); rw [abs_of_nonneg (by positivity)]; simp only [SG4, SGroup.aR]; push_cast; nlinarith only [hxb, hx0, hpi.2, pi_pos]) (by simp only [SG4, SGroup.aR]; push_cast; linarith only [hpi.2]) (j - 282) (fun q hq => by match q with | 0 => rw [env_eq_base SG4.aR 512 282 (j - 282) j 0 (by omega)]; exact ev_A_4_E_0 (j - 282) (by omega) | 1 => rw [env_eq_base SG4.aR 512 282 (j - 282) j 1 (by omega)]; exact ev_A_4_E_1 (j - 282) (by omega) | 2 => rw [env_eq_base SG4.aR 512 282 (j - 282) j 2 (by omega)]; exact ev_A_4_E_2 (j - 282) (by omega) | 3 => rw [env_eq_base SG4.aR 512 282 (j - 282) j 3 (by omega)]; exact ev_A_4_E_3 (j - 282) (by omega) | 4 => rw [env_eq_base SG4.aR 512 282 (j - 282) j 4 (by omega)]; exact ev_A_4_E_4 (j - 282) (by omega) | _ + 5 => omega) hu
  have hecE : ecoef ((230083 : ℝ) / 25000000) ((74909 : ℝ) / 100000000000) (4 + 1) ≤ ((65013169 : ℝ) / 100000000000000000000) := by simpa using ecoef_le_of_rat ((230083 : ℚ) / 25000000) ((74909 : ℚ) / 100000000000) ((65013169 : ℚ) / 100000000000000000000) (4 + 1) (by decide +kernel)
  have hey : Real.exp (-π * (((563 : ℝ) / 1024)) ^ 2 / SG4.aR) ≤ ((796553 : ℝ) / 1000000) := by
    have h := exp_pi_le (by omega : 0 < 4194304) (by positivity : 0 < 1000000) c_ev_A_4_eylo; push_cast at h
    rw [show -π * (((563 : ℝ) / 1024)) ^ 2 / SG4.aR = π * ((((-316969) : ℝ) / 4194304)) by simp [SG4, SGroup.aR]; ring]; exact h
  have htrig := group_fourier_taylor (G := SG4) (Q := 512) (M := 2048) (mT := 14) (η := 1 / (2 * 512)) (smax := 880 / 4) (Tp := ft_A_4_TpFn) (Tm := ft_A_4_TmFn) (δT := fun p => match p with | 0 => ((177554909 : ℝ) / 5000000000000000) | 1 => ((247774887 : ℝ) / 10000000000000000) | 2 => ((35850221 : ℝ) / 2500000000000000) | 3 => ((20361481 : ℝ) / 4000000000000000) | 4 => ((12466769 : ℝ) / 6250000000000000) | 5 => ((521515643 : ℝ) / 1000000000000000000) | 6 => ((122659297 : ℝ) / 1000000000000000000) | 7 => ((200436457 : ℝ) / 10000000000000000000) | 8 => ((196147417 : ℝ) / 50000000000000000000) | 9 => ((17094911 : ℝ) / 31250000000000000000) | 10 => ((719622607 : ℝ) / 10000000000000000000000) | 11 => ((454426397 : ℝ) / 50000000000000000000000) | 12 => ((126052621 : ℝ) / 100000000000000000000000) | 13 => ((340171589 : ℝ) / 1000000000000000000000000) | 14 => ((115541757 : ℝ) / 500000000000000000000000) | _ => 0) rfl (by omega) (by norm_num [SG4]) (by norm_num [SG4]) (by positivity) (by norm_num) SG4_l1 (fun k hk => by simp only [SG4, SGroup.sR, Nat.zero_add]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by (dsimp [SG4] at hk); omega : k ≤ 880)) (by positivity)) j (fun p hp => by (have hmod : j % 2048 < 2048 := by exact Nat.mod_lt j (by omega)); match p with | 0 => exact ft_A_4_T_0 (j % 2048) hmod | 1 => exact ft_A_4_T_1 (j % 2048) hmod | 2 => exact ft_A_4_T_2 (j % 2048) hmod | 3 => exact ft_A_4_T_3 (j % 2048) hmod | 4 => exact ft_A_4_T_4 (j % 2048) hmod | 5 => exact ft_A_4_T_5 (j % 2048) hmod | 6 => exact ft_A_4_T_6 (j % 2048) hmod | 7 => exact ft_A_4_T_7 (j % 2048) hmod | 8 => exact ft_A_4_T_8 (j % 2048) hmod | 9 => exact ft_A_4_T_9 (j % 2048) hmod | 10 => exact ft_A_4_T_10 (j % 2048) hmod | 11 => exact ft_A_4_T_11 (j % 2048) hmod | 12 => exact ft_A_4_T_12 (j % 2048) hmod | 13 => exact ft_A_4_T_13 (j % 2048) hmod | 14 => exact ft_A_4_T_14 (j % 2048) hmod | _ + 15 => omega) hu
  have hfg := fourier_group_prod_err (G := SG4) (m := 14) (mE := 4) (mT := 14) (Q := 512) (M := 2048) (j := j) (t := j - 282) (η := 1 / (2 * 512)) (Emax := ∑ q ∈ range (4 + 1), (fun q => match q with | 0 => (2 : ℝ) ^ 64 / 2 ^ 64 | 1 => (2 : ℝ) ^ 54 / 2 ^ 64 | 2 => (2 : ℝ) ^ 43 / 2 ^ 64 | 3 => (2 : ℝ) ^ 33 / 2 ^ 64 | 4 => (2 : ℝ) ^ 22 / 2 ^ 64 | _ => 0) q) (Ebd := fun q => match q with | 0 => (2 : ℝ) ^ 64 / 2 ^ 64 | 1 => (2 : ℝ) ^ 54 / 2 ^ 64 | 2 => (2 : ℝ) ^ 43 / 2 ^ 64 | 3 => (2 : ℝ) ^ 33 / 2 ^ 64 | 4 => (2 : ℝ) ^ 22 / 2 ^ 64 | _ => 0) (Tbd := fun r => match r with | 0 => (2 : ℝ) ^ 70 / 2 ^ 64 | 1 => (2 : ℝ) ^ 68 / 2 ^ 64 | 2 => (2 : ℝ) ^ 66 / 2 ^ 64 | 3 => (2 : ℝ) ^ 64 / 2 ^ 64 | 4 => (2 : ℝ) ^ 62 / 2 ^ 64 | 5 => (2 : ℝ) ^ 60 / 2 ^ 64 | 6 => (2 : ℝ) ^ 58 / 2 ^ 64 | 7 => (2 : ℝ) ^ 55 / 2 ^ 64 | 8 => (2 : ℝ) ^ 52 / 2 ^ 64 | 9 => (2 : ℝ) ^ 49 / 2 ^ 64 | 10 => (2 : ℝ) ^ 46 / 2 ^ 64 | 11 => (2 : ℝ) ^ 43 / 2 ^ 64 | 12 => (2 : ℝ) ^ 40 / 2 ^ 64 | 13 => (2 : ℝ) ^ 37 / 2 ^ 64 | 14 => (2 : ℝ) ^ 33 / 2 ^ 64 | _ => 0) hu ((abs_nonneg _).trans henv) ((abs_nonneg _).trans htrig) (by simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]; norm_num) SG4_l1 henv htrig (fun q hq => by match q with | 0 => have hb := ev_A_4_bd_0; simp only [Bool.and_eq_true] at hb; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]; exact div_le_div_of_nonneg_right (cb_laneInt_abs (by omega) (by norm_num) hb.1 hb.2 _) (by positivity) | 1 => have hb := ev_A_4_bd_1; simp only [Bool.and_eq_true] at hb; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]; exact div_le_div_of_nonneg_right (cb_laneInt_abs (by omega) (by norm_num) hb.1 hb.2 _) (by positivity) | 2 => have hb := ev_A_4_bd_2; simp only [Bool.and_eq_true] at hb; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]; exact div_le_div_of_nonneg_right (cb_laneInt_abs (by omega) (by norm_num) hb.1 hb.2 _) (by positivity) | 3 => have hb := ev_A_4_bd_3; simp only [Bool.and_eq_true] at hb; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]; exact div_le_div_of_nonneg_right (cb_laneInt_abs (by omega) (by norm_num) hb.1 hb.2 _) (by positivity) | 4 => have hb := ev_A_4_bd_4; simp only [Bool.and_eq_true] at hb; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]; exact div_le_div_of_nonneg_right (cb_laneInt_abs (by omega) (by norm_num) hb.1 hb.2 _) (by positivity) | _ + 5 => omega) (fun r hr => by match r with | 0 => have hb := ft_A_4_a_0; simp only [Bool.and_eq_true] at hb; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]; exact div_le_div_of_nonneg_right (cb_laneInt_abs (by omega) (by norm_num) hb.1.1.1.2 hb.1.1.2 _) (by positivity) | 1 => have hb := ft_A_4_a_1; simp only [Bool.and_eq_true] at hb; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]; exact div_le_div_of_nonneg_right (cb_laneInt_abs (by omega) (by norm_num) hb.1.1.1.2 hb.1.1.2 _) (by positivity) | 2 => have hb := ft_A_4_a_2; simp only [Bool.and_eq_true] at hb; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]; exact div_le_div_of_nonneg_right (cb_laneInt_abs (by omega) (by norm_num) hb.1.1.1.2 hb.1.1.2 _) (by positivity) | 3 => have hb := ft_A_4_a_3; simp only [Bool.and_eq_true] at hb; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]; exact div_le_div_of_nonneg_right (cb_laneInt_abs (by omega) (by norm_num) hb.1.1.1.2 hb.1.1.2 _) (by positivity) | 4 => have hb := ft_A_4_a_4; simp only [Bool.and_eq_true] at hb; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]; exact div_le_div_of_nonneg_right (cb_laneInt_abs (by omega) (by norm_num) hb.1.1.1.2 hb.1.1.2 _) (by positivity) | 5 => have hb := ft_A_4_a_5; simp only [Bool.and_eq_true] at hb; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]; exact div_le_div_of_nonneg_right (cb_laneInt_abs (by omega) (by norm_num) hb.1.1.1.2 hb.1.1.2 _) (by positivity) | 6 => have hb := ft_A_4_a_6; simp only [Bool.and_eq_true] at hb; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]; exact div_le_div_of_nonneg_right (cb_laneInt_abs (by omega) (by norm_num) hb.1.1.1.2 hb.1.1.2 _) (by positivity) | 7 => have hb := ft_A_4_a_7; simp only [Bool.and_eq_true] at hb; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]; exact div_le_div_of_nonneg_right (cb_laneInt_abs (by omega) (by norm_num) hb.1.1.1.2 hb.1.1.2 _) (by positivity) | 8 => have hb := ft_A_4_a_8; simp only [Bool.and_eq_true] at hb; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]; exact div_le_div_of_nonneg_right (cb_laneInt_abs (by omega) (by norm_num) hb.1.1.1.2 hb.1.1.2 _) (by positivity) | 9 => have hb := ft_A_4_a_9; simp only [Bool.and_eq_true] at hb; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]; exact div_le_div_of_nonneg_right (cb_laneInt_abs (by omega) (by norm_num) hb.1.1.1.2 hb.1.1.2 _) (by positivity) | 10 => have hb := ft_A_4_a_10; simp only [Bool.and_eq_true] at hb; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]; exact div_le_div_of_nonneg_right (cb_laneInt_abs (by omega) (by norm_num) hb.1.1.1.2 hb.1.1.2 _) (by positivity) | 11 => have hb := ft_A_4_a_11; simp only [Bool.and_eq_true] at hb; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]; exact div_le_div_of_nonneg_right (cb_laneInt_abs (by omega) (by norm_num) hb.1.1.1.2 hb.1.1.2 _) (by positivity) | 12 => have hb := ft_A_4_a_12; simp only [Bool.and_eq_true] at hb; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]; exact div_le_div_of_nonneg_right (cb_laneInt_abs (by omega) (by norm_num) hb.1.1.1.2 hb.1.1.2 _) (by positivity) | 13 => have hb := ft_A_4_a_13; simp only [Bool.and_eq_true] at hb; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]; exact div_le_div_of_nonneg_right (cb_laneInt_abs (by omega) (by norm_num) hb.1.1.1.2 hb.1.1.2 _) (by positivity) | 14 => have hb := ft_A_4_a_14; simp only [Bool.and_eq_true] at hb; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]; exact div_le_div_of_nonneg_right (cb_laneInt_abs (by omega) (by norm_num) hb.1.1.1.2 hb.1.1.2 _) (by positivity) | _ + 15 => omega) le_rfl
  rw [show u / (2 * (512 : ℝ)) = 1 / (2 * 512) * u by ring]
  refine hfg.trans ?_
  have hpowT : (2 * π * (880 / 4) * (1 / (2 * 512))) ^ (14 + 1) ≤ (2 * (3141593 / 1000000) * (880 / 4) * (1 / (2 * 512))) ^ (14 + 1) := pow_le_pow_left₀ (by positivity) (by linarith only [hpi.2]) (14 + 1)
  have hsq_le : 2 / Real.sqrt SG4.aR ≤ (18446744073709551616 + 1 : ℝ) / 2 ^ 64 := by linarith only [(abs_le.mp isq_4_near).1]
  have hprod1 : 2 / Real.sqrt SG4.aR * Real.exp (-π * (((563 : ℝ) / 1024)) ^ 2 / SG4.aR) ≤ ((18446744073709551616 + 1 : ℝ) / 2 ^ 64) * ((796553 : ℝ) / 1000000) := mul_le_mul hsq_le hey (Real.exp_nonneg _) (by positivity)
  have hprod2 : 2 / Real.sqrt SG4.aR * Real.exp (-π * (((563 : ℝ) / 1024)) ^ 2 / SG4.aR) * ecoef ((230083 : ℝ) / 25000000) ((74909 : ℝ) / 100000000000) (4 + 1) ≤ ((18446744073709551616 + 1 : ℝ) / 2 ^ 64) * ((796553 : ℝ) / 1000000) * ((65013169 : ℝ) / 100000000000000000000) := mul_le_mul hprod1 hecE (ecoef_nonneg (by norm_num) (by norm_num) (4 + 1)) (by positivity)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [Nat.factorial] at hpowT hprod2 ⊢; linarith only [hpowT, hprod2]

noncomputable def ev_A_5_EpFn : ℕ → ℕ | 0 => ev_A_5_Ep_0 | 1 => ev_A_5_Ep_1 | 2 => ev_A_5_Ep_2 | 3 => ev_A_5_Ep_3 | 4 => ev_A_5_Ep_4 | _ => 0
noncomputable def ev_A_5_EmFn : ℕ → ℕ | 0 => ev_A_5_Em_0 | 1 => ev_A_5_Em_1 | 2 => ev_A_5_Em_2 | 3 => ev_A_5_Em_3 | 4 => ev_A_5_Em_4 | _ => 0
noncomputable def ft_A_5_TpFn : ℕ → ℕ | 0 => ft_A_5_Tp_0 | 1 => ft_A_5_Tp_1 | 2 => ft_A_5_Tp_2 | 3 => ft_A_5_Tp_3 | 4 => ft_A_5_Tp_4 | 5 => ft_A_5_Tp_5 | 6 => ft_A_5_Tp_6 | 7 => ft_A_5_Tp_7 | 8 => ft_A_5_Tp_8 | 9 => ft_A_5_Tp_9 | 10 => ft_A_5_Tp_10 | 11 => ft_A_5_Tp_11 | 12 => ft_A_5_Tp_12 | 13 => ft_A_5_Tp_13 | 14 => ft_A_5_Tp_14 | _ => 0
noncomputable def ft_A_5_TmFn : ℕ → ℕ | 0 => ft_A_5_Tm_0 | 1 => ft_A_5_Tm_1 | 2 => ft_A_5_Tm_2 | 3 => ft_A_5_Tm_3 | 4 => ft_A_5_Tm_4 | 5 => ft_A_5_Tm_5 | 6 => ft_A_5_Tm_6 | 7 => ft_A_5_Tm_7 | 8 => ft_A_5_Tm_8 | 9 => ft_A_5_Tm_9 | 10 => ft_A_5_Tm_10 | 11 => ft_A_5_Tm_11 | 12 => ft_A_5_Tm_12 | 13 => ft_A_5_Tm_13 | 14 => ft_A_5_Tm_14 | _ => 0
private lemma ev_A_5_E_0 : ∀ k < 4070, |(laneInt 80 ev_A_5_Ep_0 ev_A_5_Em_0 k : ℝ) / 2 ^ 64 - 2 / Real.sqrt SG5.aR * Real.exp (-π * (1 / SG5.aR) * (((282 + k : ℤ) : ℝ) / 512) ^ 2) * ecoef ((((282 + k : ℤ) : ℝ)) * (-2 * π * (1 / SG5.aR) * (1 / (2 * 512)) / 512)) (-π * (1 / SG5.aR) * (1 / (2 * 512)) ^ 2) 0| ≤ ((431621383 : ℝ) / 10000000000000000000) := by
  have hrec := ev_A_5_rec; simp only [Bool.and_eq_true, beq_iff_eq] at hrec
  rcases hrec with ⟨⟨⟨⟨he0e, hd0e⟩, hdchk⟩, hechk⟩, hscchk⟩
  have he0 := exp_pi_near (by omega : 0 < 524288) c_ev_A_5_e0
  have hd0 := exp_pi_near (by omega : 0 < 2097152) c_ev_A_5_d0
  have hw := exp_pi_near (by omega : 0 < 1048576) c_ev_A_5_w
  have hdw := checkScaleConstW_of_forall 80 80 18446688806309906054 0 64 36893488147419103232 4069 _ 0 _ 0 (fun k hk => by simpa using checkScaleConstChk_sound 256 80 80 18446688806309906054 0 64 36893488147419103232 16 0 4069 _ 0 _ 0 hdchk k (by omega) (by omega))
  have hew := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 4069 _ 0 _ 0 _ 0 (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 16 0 4069 _ 0 _ 0 _ 0 hechk k (by omega) (by omega))
  have hsc := checkScaleConstW_of_forall 80 80 13043817825332782212 0 64 36893488147419103232 4070 _ 0 _ 0 (fun k hk => by simpa using checkScaleConstChk_sound 256 80 80 13043817825332782212 0 64 36893488147419103232 16 0 4070 _ 0 _ 0 hscchk k (by omega) (by omega))
  have her := exp_rec_cert_sound (W := 80) (P := 64) (N := 4069) (tol := 36893488147419103232) (c := 1 / SG5.aR) (y0 := 282 / 512) (Δ := 1 / 512) (e0 := 16 / 2 ^ 64) (ew := 16 / 2 ^ 64) (by norm_num [SG5, SGroup.aR]) (by norm_num) (by norm_num) (by positivity) (by positivity) (by rw [he0e]; convert he0 using 3; simp [SG5, SGroup.aR]; ring) (by rw [hd0e]; convert hd0 using 3; simp [SG5, SGroup.aR]; ring) (by convert hw using 3; simp [SG5, SGroup.aR]; ring) hdw hew (by norm_num) (by norm_num)
  have hisq := isq_5_near
  have ha0 : 0 < SG5.aR := by norm_num [SG5, SGroup.aR]
  have hMc : |2 / Real.sqrt SG5.aR| ≤ (13043817825332782212 + 1 : ℝ) / 2 ^ 64 := by rw [abs_of_pos (by positivity)]; linarith only [(abs_le.mp hisq).1]
  have hss := scale_const_stream_sound hsc (by simpa using hisq) hMc (x := fun k => Real.exp (-π * (1 / SG5.aR) * ((282 : ℝ) / 512 + k * (1 / 512)) ^ 2)) (δx := 16 / 2 ^ 64 + (4069 : ℝ) * (2 * (16 / 2 ^ 64 + (4069 : ℝ) * (2 * (16 / 2 ^ 64) + (36893488147419103232 : ℝ) / 2 ^ 128)) + (36893488147419103232 : ℝ) / 2 ^ 128)) (fun k hk => by have h := her k (by omega); simp only [laneInt, lane_zero, Nat.cast_zero, sub_zero] at h ⊢; exact h.trans (by (have hkR : (k : ℝ) ≤ 4069 := by exact_mod_cast (by omega : k ≤ 4069)); push_cast; linarith only [hkR])) (by positivity) (by positivity)
  intro k hk; have hs := hss k hk; simp only [ev_A_5_Em_0, laneInt, lane_zero, Nat.cast_zero, sub_zero] at hs ⊢
  have hex1 : |Real.exp (-π * (1 / SG5.aR) * ((282 : ℝ) / 512 + k * (1 / 512)) ^ 2)| ≤ 1 := by rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.mpr (by rw [show -π * (1 / SG5.aR) * ((282 : ℝ) / 512 + k * (1 / 512)) ^ 2 = -(π * (1 / SG5.aR) * ((282 : ℝ) / 512 + k * (1 / 512)) ^ 2) by ring]; exact neg_nonpos.mpr (by positivity))
  simp only [ecoef_zero, mul_one, Int.cast_add, Int.cast_natCast, Int.cast_ofNat, show ((282 : ℝ) + k) / 512 = (282 : ℝ) / 512 + k * (1 / 512) by ring]
  exact hs.trans (by push_cast; linarith only [hex1])
private lemma ev_A_5_al : |(((0 : ℤ) - 27633741218861 : ℤ) : ℝ) / 2 ^ 64 - (-2 * π * (1 / SG5.aR) * (1 / (2 * 512)) / 512)| ≤ 16 / 2 ^ 64 := by have h := pi_mul_near (by omega : 0 < 2097152) c_ev_A_5_al; convert h using 2; simp [SG5, SGroup.aR]; ring
private lemma ev_A_5_tb : |(((0 : ℤ) - 13816870609431 : ℤ) : ℝ) / 2 ^ 64 - 2 * (-π * (1 / SG5.aR) * (1 / (2 * 512)) ^ 2)| ≤ 16 / 2 ^ 64 := by have h := pi_mul_near (by omega : 0 < 4194304) c_ev_A_5_tb; convert h using 2; simp [SG5, SGroup.aR]; ring
private lemma ev_A_5_E_1 : ∀ k < 4070, |(laneInt 80 ev_A_5_Ep_1 ev_A_5_Em_1 k : ℝ) / 2 ^ 64 - 2 / Real.sqrt SG5.aR * Real.exp (-π * (1 / SG5.aR) * (((282 + k : ℤ) : ℝ) / 512) ^ 2) * ecoef ((((282 + k : ℤ) : ℝ)) * (-2 * π * (1 / SG5.aR) * (1 / (2 * 512)) / 512)) (-π * (1 / SG5.aR) * (1 / (2 * 512)) ^ 2) 1| ≤ ((142550689 : ℝ) / 500000000000000000000) := fun k hk => by
  have hb0 := ev_A_5_bd_0; simp only [Bool.and_eq_true] at hb0
  have hchk := checkEserStream_of_forall 80 64 1 36893488147419103232 0 27633741218861 0 0 4070 282 0 0 ev_A_5_Ep_0 0 ev_A_5_Ep_1 ev_A_5_Em_1 (fun r hr => by simpa using checkEserChk_sound 256 80 64 1 36893488147419103232 0 27633741218861 0 0 16 0 4070 282 0 0 _ _ _ _ ev_A_5_eser_1 r (by omega) (by omega))
  have hm := mul_idx_scale_sound (by omega : 0 < 1) hchk ev_A_5_al (u := fun r => 2 / Real.sqrt SG5.aR * Real.exp (-π * (1 / SG5.aR) * (((282 + r : ℤ) : ℝ) / 512) ^ 2)) (δu := ((431621383 : ℝ) / 10000000000000000000)) (Mu := (2 : ℝ) ^ 64 / 2 ^ 64 + ((431621383 : ℝ) / 10000000000000000000)) (fun r hr => by simpa [ev_A_5_Em_0, ecoef_zero] using ev_A_5_E_0 r hr) (fun r hr => abs_exact_le_of_cb (by omega) (by norm_num) hb0.1 hb0.2 (by simpa [ecoef_zero] using ev_A_5_E_0 r hr)) (by positivity) (by positivity) k hk
  rw [show 2 / Real.sqrt SG5.aR * Real.exp (-π * (1 / SG5.aR) * (((282 + k : ℤ) : ℝ) / 512) ^ 2) * ecoef ((((282 + k : ℤ) : ℝ)) * (-2 * π * (1 / SG5.aR) * (1 / (2 * 512)) / 512)) (-π * (1 / SG5.aR) * (1 / (2 * 512)) ^ 2) 1 = (((282 + k : ℤ) : ℝ)) * (-2 * π * (1 / SG5.aR) * (1 / (2 * 512)) / 512) * (2 / Real.sqrt SG5.aR * Real.exp (-π * (1 / SG5.aR) * (((282 + k : ℤ) : ℝ) / 512) ^ 2)) / (1 : ℕ) by simp [ecoef]; ring]
  refine hm.trans ?_
  have hkR : (k : ℝ) ≤ 4069 := by exact_mod_cast (by omega : k ≤ 4069)
  simp only [Int.cast_add, Int.cast_ofNat, Int.cast_natCast, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (282 : ℝ) + k)]
  norm_num; linarith only [hkR]
private lemma ev_A_5_E_2 : ∀ k < 4070, |(laneInt 80 ev_A_5_Ep_2 ev_A_5_Em_2 k : ℝ) / 2 ^ 64 - 2 / Real.sqrt SG5.aR * Real.exp (-π * (1 / SG5.aR) * (((282 + k : ℤ) : ℝ) / 512) ^ 2) * ecoef ((((282 + k : ℤ) : ℝ)) * (-2 * π * (1 / SG5.aR) * (1 / (2 * 512)) / 512)) (-π * (1 / SG5.aR) * (1 / (2 * 512)) ^ 2) 2| ≤ ((29584619 : ℝ) / 31250000000000000000000) := fun k hk => by
  have hb0 := ev_A_5_bd_0; have hb1 := ev_A_5_bd_1; simp only [Bool.and_eq_true] at hb0 hb1
  have hchk := checkEserStream_of_forall 80 64 2 36893488147419103232 0 27633741218861 0 13816870609431 4070 282 ev_A_5_Ep_0 ev_A_5_Em_0 ev_A_5_Ep_1 ev_A_5_Em_1 ev_A_5_Ep_2 ev_A_5_Em_2 (fun r hr => by simpa using checkEserChk_sound 256 80 64 2 36893488147419103232 0 27633741218861 0 13816870609431 16 0 4070 282 _ _ _ _ _ _ ev_A_5_eser_2 r (by omega) (by omega))
  have hm := eser_step_sound (p := 0) hchk ev_A_5_al ev_A_5_tb (base := fun r => 2 / Real.sqrt SG5.aR * Real.exp (-π * (1 / SG5.aR) * (((282 + r : ℤ) : ℝ) / 512) ^ 2)) (δ0 := ((431621383 : ℝ) / 10000000000000000000)) (δ1 := ((142550689 : ℝ) / 500000000000000000000)) (M0 := (2 : ℝ) ^ 64 / 2 ^ 64 + ((431621383 : ℝ) / 10000000000000000000)) (M1 := (2 : ℝ) ^ 53 / 2 ^ 64 + ((142550689 : ℝ) / 500000000000000000000)) ev_A_5_E_0 ev_A_5_E_1 (fun r hr => abs_exact_le_of_cb (by omega) (by norm_num) hb0.1 hb0.2 (ev_A_5_E_0 r hr)) (fun r hr => abs_exact_le_of_cb (by omega) (by norm_num) hb1.1 hb1.2 (ev_A_5_E_1 r hr)) (by positivity) (by positivity) (by positivity) (by positivity) k hk
  refine hm.trans ?_
  have hkR : (k : ℝ) ≤ 4069 := by exact_mod_cast (by omega : k ≤ 4069)
  simp only [Int.cast_add, Int.cast_ofNat, Int.cast_natCast, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (282 : ℝ) + k)]
  norm_num; linarith only [hkR]
private lemma ev_A_5_E_3 : ∀ k < 4070, |(laneInt 80 ev_A_5_Ep_3 ev_A_5_Em_3 k : ℝ) / 2 ^ 64 - 2 / Real.sqrt SG5.aR * Real.exp (-π * (1 / SG5.aR) * (((282 + k : ℤ) : ℝ) / 512) ^ 2) * ecoef ((((282 + k : ℤ) : ℝ)) * (-2 * π * (1 / SG5.aR) * (1 / (2 * 512)) / 512)) (-π * (1 / SG5.aR) * (1 / (2 * 512)) ^ 2) 3| ≤ ((218268821 : ℝ) / 100000000000000000000000000) := fun k hk => by
  have hb0 := ev_A_5_bd_1; have hb1 := ev_A_5_bd_2; simp only [Bool.and_eq_true] at hb0 hb1
  have hchk := checkEserStream_of_forall 80 64 3 55340232221128654848 0 27633741218861 0 13816870609431 4070 282 ev_A_5_Ep_1 ev_A_5_Em_1 ev_A_5_Ep_2 ev_A_5_Em_2 ev_A_5_Ep_3 ev_A_5_Em_3 (fun r hr => by simpa using checkEserChk_sound 256 80 64 3 55340232221128654848 0 27633741218861 0 13816870609431 16 0 4070 282 _ _ _ _ _ _ ev_A_5_eser_3 r (by omega) (by omega))
  have hm := eser_step_sound (p := 1) hchk ev_A_5_al ev_A_5_tb (base := fun r => 2 / Real.sqrt SG5.aR * Real.exp (-π * (1 / SG5.aR) * (((282 + r : ℤ) : ℝ) / 512) ^ 2)) (δ0 := ((142550689 : ℝ) / 500000000000000000000)) (δ1 := ((29584619 : ℝ) / 31250000000000000000000)) (M0 := (2 : ℝ) ^ 53 / 2 ^ 64 + ((142550689 : ℝ) / 500000000000000000000)) (M1 := (2 : ℝ) ^ 42 / 2 ^ 64 + ((29584619 : ℝ) / 31250000000000000000000)) ev_A_5_E_1 ev_A_5_E_2 (fun r hr => abs_exact_le_of_cb (by omega) (by norm_num) hb0.1 hb0.2 (ev_A_5_E_1 r hr)) (fun r hr => abs_exact_le_of_cb (by omega) (by norm_num) hb1.1 hb1.2 (ev_A_5_E_2 r hr)) (by positivity) (by positivity) (by positivity) (by positivity) k hk
  refine hm.trans ?_
  have hkR : (k : ℝ) ≤ 4069 := by exact_mod_cast (by omega : k ≤ 4069)
  simp only [Int.cast_add, Int.cast_ofNat, Int.cast_natCast, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (282 : ℝ) + k)]
  norm_num; linarith only [hkR]
private lemma ev_A_5_E_4 : ∀ k < 4070, |(laneInt 80 ev_A_5_Ep_4 ev_A_5_Em_4 k : ℝ) / 2 ^ 64 - 2 / Real.sqrt SG5.aR * Real.exp (-π * (1 / SG5.aR) * (((282 + k : ℤ) : ℝ) / 512) ^ 2) * ecoef ((((282 + k : ℤ) : ℝ)) * (-2 * π * (1 / SG5.aR) * (1 / (2 * 512)) / 512)) (-π * (1 / SG5.aR) * (1 / (2 * 512)) ^ 2) 4| ≤ ((110979161 : ℝ) / 2500000000000000000000000000) := fun k hk => by
  have hb0 := ev_A_5_bd_2; have hb1 := ev_A_5_bd_3; simp only [Bool.and_eq_true] at hb0 hb1
  have hchk := checkEserStream_of_forall 80 64 4 55340232221128654848 0 27633741218861 0 13816870609431 4070 282 ev_A_5_Ep_2 ev_A_5_Em_2 ev_A_5_Ep_3 ev_A_5_Em_3 ev_A_5_Ep_4 ev_A_5_Em_4 (fun r hr => by simpa using checkEserChk_sound 256 80 64 4 55340232221128654848 0 27633741218861 0 13816870609431 16 0 4070 282 _ _ _ _ _ _ ev_A_5_eser_4 r (by omega) (by omega))
  have hm := eser_step_sound (p := 2) hchk ev_A_5_al ev_A_5_tb (base := fun r => 2 / Real.sqrt SG5.aR * Real.exp (-π * (1 / SG5.aR) * (((282 + r : ℤ) : ℝ) / 512) ^ 2)) (δ0 := ((29584619 : ℝ) / 31250000000000000000000)) (δ1 := ((218268821 : ℝ) / 100000000000000000000000000)) (M0 := (2 : ℝ) ^ 42 / 2 ^ 64 + ((29584619 : ℝ) / 31250000000000000000000)) (M1 := (2 : ℝ) ^ 31 / 2 ^ 64 + ((218268821 : ℝ) / 100000000000000000000000000)) ev_A_5_E_2 ev_A_5_E_3 (fun r hr => abs_exact_le_of_cb (by omega) (by norm_num) hb0.1 hb0.2 (ev_A_5_E_2 r hr)) (fun r hr => abs_exact_le_of_cb (by omega) (by norm_num) hb1.1 hb1.2 (ev_A_5_E_3 r hr)) (by positivity) (by positivity) (by positivity) (by positivity) k hk
  refine hm.trans ?_
  have hkR : (k : ℝ) ≤ 4069 := by exact_mod_cast (by omega : k ≤ 4069)
  simp only [Int.cast_add, Int.cast_ofNat, Int.cast_natCast, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (282 : ℝ) + k)]
  norm_num; linarith only [hkR]
private lemma ft_A_5_alu : |(((28296951008113761 : ℤ) - 0 : ℤ) : ℝ) / 2 ^ 64 - (2 * π * (1 / (2 * 512)) / 4)| ≤ 16 / 2 ^ 64 := by have h := pi_mul_near (by omega : 0 < 2048) c_ft_A_5_alu; convert h using 2; ring
private lemma ft_A_5_u_snd_0 : ∀ k < 881, |(laneInt 80 ft_A_5_up_0 ft_A_5_um_0 k : ℝ) / 2 ^ 64 - SG5.cR k * (2 * π * SG5.sR k * (1 / (2 * 512))) ^ 0 / (Nat.factorial 0 : ℝ)| ≤ 0 := fun k _ => by
  simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one, ft_A_5_up_0, ft_A_5_um_0]
  rw [laneInt_shiftLeft_16 (fun r => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) g5_cp_bd r) (Nat.pow_le_pow_right (by omega) (by omega))) (fun r => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) g5_cm_bd r) (Nat.pow_le_pow_right (by omega) (by omega))), SGroup.cR]
  dsimp only [SG5]; rw [sub_self, abs_zero]
private lemma ft_A_5_T_0 : ∀ r < 2048, |(laneInt 80 ft_A_5_Tp_0 ft_A_5_Tm_0 r : ℝ) / 2 ^ 64 - (∑ k ∈ range 881, I ^ 0 * Complex.ofReal (SG5.cR k * (2 * π * SG5.sR k * (1 / (2 * 512))) ^ 0 / (Nat.factorial 0 : ℝ)) * Complex.exp (2 * π * I * (k : ℂ) * (r : ℂ) / ((2048 : ℕ) : ℂ))).re| ≤ ((230859467 : ℝ) / 5000000000000000) := by
  have hch_bd := ch2048_bd; simp only [Bool.and_eq_true] at hch_bd
  rcases hch_bd with ⟨⟨⟨hcrp_b, hcrm_b⟩, hcip_b⟩, hcim_b⟩
  have ha_c := ft_A_5_a_0; simp only [Bool.and_eq_true] at ha_c
  rcases ha_c with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hup_b, hum_b⟩, harp_b⟩, harm_b⟩, haip_b⟩, haim_b⟩, _⟩, _⟩, hmr⟩, hmi⟩
  have hmrw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 881 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 4 0 881 _ _ _ _ _ _ hmr k (by omega) (by omega))
  have hmiw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 881 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 4 0 881 _ _ _ _ _ _ hmi k (by omega) (by omega))
  have ha_s := mul_real_chirp_sound hmrw hmiw ft_A_5_u_snd_0 (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hup_b hum_b (ft_A_5_u_snd_0 k hk)) (fun k hk => ch2048_sound k (by omega)) (fun k _ => by rw [show π * I * ((k : ℂ) ^ 2) / 2048 = (((π * ((k : ℝ) ^ 2) / 2048 : ℝ) : ℂ)) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]) (by positivity) (by positivity)
  have hL1p : ∑ k ∈ range 881, |SG5.cR k * (2 * π * SG5.sR k * (1 / (2 * 512))) ^ 0 / (Nat.factorial 0 : ℝ)| ≤ ((86098792366765640 : ℝ) / 2 ^ 48) * (2 * π * (880 / 4) * (1 / (2 * 512))) ^ 0 / (Nat.factorial 0 : ℝ) := by
    calc _ ≤ ∑ k ∈ range 881, |SG5.cR k| * ((2 * π * (880 / 4) * (1 / (2 * 512))) ^ 0 / (Nat.factorial 0 : ℝ)) := Finset.sum_le_sum fun k hk => by
          have hsr0 : 0 ≤ SG5.sR k := by unfold SGroup.sR; positivity
          rw [abs_div, abs_mul, abs_pow, abs_of_nonneg (a := 2 * π * SG5.sR k * (1 / (2 * 512))) (by positivity), abs_of_pos (a := (Nat.factorial 0 : ℝ)) (Nat.cast_pos.mpr (Nat.factorial_pos 0)), mul_div_assoc]
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 0) (by positivity)) (abs_nonneg _)
          have hsk : SG5.sR k ≤ (880 : ℝ) / 4 := by simp only [SG5, SGroup.sR, Nat.zero_add]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by have := Finset.mem_range.mp hk; omega : k ≤ 880)) (by positivity)
          have : 0 ≤ π := pi_pos.le; nlinarith only [hsk, this]
      _ = (∑ k ∈ range 881, |SG5.cR k|) * _ := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right SG5_l1 (by positivity)
  have hbt := bluestein_cert_sound (K := 881) (M := 2048) (shift := 880) (lenOut := 2048) (B := 65) (tol := 680564733841876926926749214863536422912) (cs := 256) (chunks := 8) (p := 0) (by omega) (by omega) rfl (by omega) (by norm_num) (by norm_num) (by norm_num) (fun k _ => cb_lane (by omega) (by norm_num) harp_b k) (fun k _ => cb_lane (by omega) (by norm_num) harm_b k) (fun k _ => cb_lane (by omega) (by norm_num) haip_b k) (fun k _ => cb_lane (by omega) (by norm_num) haim_b k) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrp_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrm_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcip_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcim_b d) (Nat.pow_le_pow_right (by omega) (by omega))) ha_s hL1p (fun d hd => ch2048_sound d (by omega)) (fun r hr => by rw [rotChirp_mod4 0]; exact norm_rotChirp_0 (ch2048_sound r (by omega))) (by positivity) (by positivity) ft_A_5_conv_0
  intro r hr; refine (hbt r hr).trans ?_; norm_num [Nat.factorial]
private lemma ft_A_5_u_snd_1 : ∀ k < 881, |(laneInt 80 ft_A_5_up_1 ft_A_5_um_1 k : ℝ) / 2 ^ 64 - SG5.cR k * (2 * π * SG5.sR k * (1 / (2 * 512))) ^ 1 / (Nat.factorial 1 : ℝ)| ≤ ((3053547 : ℝ) / 4000000000000000000000) := fun k hk => by
  have hap := ft_A_5_a_0; simp only [Bool.and_eq_true] at hap
  have hchk := checkEserStream_of_forall 80 64 1 36893488147419103232 28296951008113761 0 0 0 881 0 0 0 ft_A_5_up_0 ft_A_5_um_0 ft_A_5_up_1 ft_A_5_um_1 (fun r hr => by simpa using checkEserChk_sound 256 80 64 1 36893488147419103232 28296951008113761 0 0 0 4 0 881 0 0 0 _ _ _ _ ft_A_5_u_1 r (by omega) (by omega))
  have hm := mul_idx_scale_sound (by omega : 0 < 1) hchk ft_A_5_alu (u := fun r => SG5.cR r * (2 * π * SG5.sR r * (1 / (2 * 512))) ^ 0 / (Nat.factorial 0 : ℝ)) (δu := 0) (Mu := (2 : ℝ) ^ 64 / 2 ^ 64 + 0) ft_A_5_u_snd_0 (fun r hr => abs_exact_le_of_cb (by omega) (by norm_num) hap.1.1.1.1.1.1.1.1.1 hap.1.1.1.1.1.1.1.1.2 (ft_A_5_u_snd_0 r hr)) (by positivity) (by positivity) k hk
  rw [show SG5.cR k * (2 * π * SG5.sR k * (1 / (2 * 512))) ^ 1 / (Nat.factorial 1 : ℝ) = ((0 + (k : ℤ) : ℤ) : ℝ) * (2 * π * (1 / (2 * 512)) / 4) * (SG5.cR k * (2 * π * SG5.sR k * (1 / (2 * 512))) ^ 0 / (Nat.factorial 0 : ℝ)) / (1 : ℕ) by simp only [SG5, SGroup.sR, Nat.zero_add, Nat.factorial_succ, pow_succ]; push_cast; ring]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
  have hkR : (k : ℝ) ≤ 880 := by exact_mod_cast (by omega : k ≤ 880)
  norm_num; linarith only [hkR]
private lemma ft_A_5_T_1 : ∀ r < 2048, |(laneInt 80 ft_A_5_Tp_1 ft_A_5_Tm_1 r : ℝ) / 2 ^ 64 - (∑ k ∈ range 881, I ^ 1 * Complex.ofReal (SG5.cR k * (2 * π * SG5.sR k * (1 / (2 * 512))) ^ 1 / (Nat.factorial 1 : ℝ)) * Complex.exp (2 * π * I * (k : ℂ) * (r : ℂ) / ((2048 : ℕ) : ℂ))).re| ≤ ((195843439 : ℝ) / 5000000000000000) := by
  have hch_bd := ch2048_bd; simp only [Bool.and_eq_true] at hch_bd
  rcases hch_bd with ⟨⟨⟨hcrp_b, hcrm_b⟩, hcip_b⟩, hcim_b⟩
  have ha_c := ft_A_5_a_1; simp only [Bool.and_eq_true] at ha_c
  rcases ha_c with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hup_b, hum_b⟩, harp_b⟩, harm_b⟩, haip_b⟩, haim_b⟩, _⟩, _⟩, hmr⟩, hmi⟩
  have hmrw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 881 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 4 0 881 _ _ _ _ _ _ hmr k (by omega) (by omega))
  have hmiw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 881 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 4 0 881 _ _ _ _ _ _ hmi k (by omega) (by omega))
  have ha_s := mul_real_chirp_sound hmrw hmiw ft_A_5_u_snd_1 (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hup_b hum_b (ft_A_5_u_snd_1 k hk)) (fun k hk => ch2048_sound k (by omega)) (fun k _ => by rw [show π * I * ((k : ℂ) ^ 2) / 2048 = (((π * ((k : ℝ) ^ 2) / 2048 : ℝ) : ℂ)) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]) (by positivity) (by positivity)
  have hL1p : ∑ k ∈ range 881, |SG5.cR k * (2 * π * SG5.sR k * (1 / (2 * 512))) ^ 1 / (Nat.factorial 1 : ℝ)| ≤ ((86098792366765640 : ℝ) / 2 ^ 48) * (2 * π * (880 / 4) * (1 / (2 * 512))) ^ 1 / (Nat.factorial 1 : ℝ) := by
    calc _ ≤ ∑ k ∈ range 881, |SG5.cR k| * ((2 * π * (880 / 4) * (1 / (2 * 512))) ^ 1 / (Nat.factorial 1 : ℝ)) := Finset.sum_le_sum fun k hk => by
          have hsr0 : 0 ≤ SG5.sR k := by unfold SGroup.sR; positivity
          rw [abs_div, abs_mul, abs_pow, abs_of_nonneg (a := 2 * π * SG5.sR k * (1 / (2 * 512))) (by positivity), abs_of_pos (a := (Nat.factorial 1 : ℝ)) (Nat.cast_pos.mpr (Nat.factorial_pos 1)), mul_div_assoc]
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 1) (by positivity)) (abs_nonneg _)
          have hsk : SG5.sR k ≤ (880 : ℝ) / 4 := by simp only [SG5, SGroup.sR, Nat.zero_add]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by have := Finset.mem_range.mp hk; omega : k ≤ 880)) (by positivity)
          have : 0 ≤ π := pi_pos.le; nlinarith only [hsk, this]
      _ = (∑ k ∈ range 881, |SG5.cR k|) * _ := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right SG5_l1 (by positivity)
  have hbt := bluestein_cert_sound (K := 881) (M := 2048) (shift := 880) (lenOut := 2048) (B := 65) (tol := 680564733841876926926749214863536422912) (cs := 256) (chunks := 8) (p := 1) (by omega) (by omega) rfl (by omega) (by norm_num) (by norm_num) (by norm_num) (fun k _ => cb_lane (by omega) (by norm_num) harp_b k) (fun k _ => cb_lane (by omega) (by norm_num) harm_b k) (fun k _ => cb_lane (by omega) (by norm_num) haip_b k) (fun k _ => cb_lane (by omega) (by norm_num) haim_b k) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrp_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrm_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcip_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcim_b d) (Nat.pow_le_pow_right (by omega) (by omega))) ha_s hL1p (fun d hd => ch2048_sound d (by omega)) (fun r hr => by rw [rotChirp_mod4 1]; exact norm_rotChirp_1 (ch2048_sound r (by omega))) (by positivity) (by positivity) ft_A_5_conv_1
  have hpi := pi_bounds
  have hpow : (2 * π * (880 / 4) * (1 / (2 * 512))) ^ 1 ≤ (2 * (3141593 / 1000000) * (880 / 4) * (1 / (2 * 512))) ^ 1 := pow_le_pow_left₀ (by positivity) (by linarith only [hpi.2]) 1
  intro r hr; refine (hbt r hr).trans ?_
  norm_num [Nat.factorial] at hpow ⊢; linarith only [hpow]
private lemma ft_A_5_u_snd_2 : ∀ k < 881, |(laneInt 80 ft_A_5_up_2 ft_A_5_um_2 k : ℝ) / 2 ^ 64 - SG5.cR k * (2 * π * SG5.sR k * (1 / (2 * 512))) ^ 2 / (Nat.factorial 2 : ℝ)| ≤ ((706122861 : ℝ) / 1000000000000000000000000) := fun k hk => by
  have hap := ft_A_5_a_1; simp only [Bool.and_eq_true] at hap
  have hchk := checkEserStream_of_forall 80 64 2 36893488147419103232 28296951008113761 0 0 0 881 0 0 0 ft_A_5_up_1 ft_A_5_um_1 ft_A_5_up_2 ft_A_5_um_2 (fun r hr => by simpa using checkEserChk_sound 256 80 64 2 36893488147419103232 28296951008113761 0 0 0 4 0 881 0 0 0 _ _ _ _ ft_A_5_u_2 r (by omega) (by omega))
  have hm := mul_idx_scale_sound (by omega : 0 < 2) hchk ft_A_5_alu (u := fun r => SG5.cR r * (2 * π * SG5.sR r * (1 / (2 * 512))) ^ 1 / (Nat.factorial 1 : ℝ)) (δu := ((3053547 : ℝ) / 4000000000000000000000)) (Mu := (2 : ℝ) ^ 63 / 2 ^ 64 + ((3053547 : ℝ) / 4000000000000000000000)) ft_A_5_u_snd_1 (fun r hr => abs_exact_le_of_cb (by omega) (by norm_num) hap.1.1.1.1.1.1.1.1.1 hap.1.1.1.1.1.1.1.1.2 (ft_A_5_u_snd_1 r hr)) (by positivity) (by positivity) k hk
  rw [show SG5.cR k * (2 * π * SG5.sR k * (1 / (2 * 512))) ^ 2 / (Nat.factorial 2 : ℝ) = ((0 + (k : ℤ) : ℤ) : ℝ) * (2 * π * (1 / (2 * 512)) / 4) * (SG5.cR k * (2 * π * SG5.sR k * (1 / (2 * 512))) ^ 1 / (Nat.factorial 1 : ℝ)) / (2 : ℕ) by simp only [SG5, SGroup.sR, Nat.zero_add, Nat.factorial_succ, pow_succ]; push_cast; ring]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
  have hkR : (k : ℝ) ≤ 880 := by exact_mod_cast (by omega : k ≤ 880)
  norm_num; linarith only [hkR]
private lemma ft_A_5_T_2 : ∀ r < 2048, |(laneInt 80 ft_A_5_Tp_2 ft_A_5_Tm_2 r : ℝ) / 2 ^ 64 - (∑ k ∈ range 881, I ^ 2 * Complex.ofReal (SG5.cR k * (2 * π * SG5.sR k * (1 / (2 * 512))) ^ 2 / (Nat.factorial 2 : ℝ)) * Complex.exp (2 * π * I * (k : ℂ) * (r : ℂ) / ((2048 : ℕ) : ℂ))).re| ≤ ((60133629 : ℝ) / 2500000000000000) := by
  have hch_bd := ch2048_bd; simp only [Bool.and_eq_true] at hch_bd
  rcases hch_bd with ⟨⟨⟨hcrp_b, hcrm_b⟩, hcip_b⟩, hcim_b⟩
  have ha_c := ft_A_5_a_2; simp only [Bool.and_eq_true] at ha_c
  rcases ha_c with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hup_b, hum_b⟩, harp_b⟩, harm_b⟩, haip_b⟩, haim_b⟩, _⟩, _⟩, hmr⟩, hmi⟩
  have hmrw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 881 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 4 0 881 _ _ _ _ _ _ hmr k (by omega) (by omega))
  have hmiw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 881 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 4 0 881 _ _ _ _ _ _ hmi k (by omega) (by omega))
  have ha_s := mul_real_chirp_sound hmrw hmiw ft_A_5_u_snd_2 (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hup_b hum_b (ft_A_5_u_snd_2 k hk)) (fun k hk => ch2048_sound k (by omega)) (fun k _ => by rw [show π * I * ((k : ℂ) ^ 2) / 2048 = (((π * ((k : ℝ) ^ 2) / 2048 : ℝ) : ℂ)) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]) (by positivity) (by positivity)
  have hL1p : ∑ k ∈ range 881, |SG5.cR k * (2 * π * SG5.sR k * (1 / (2 * 512))) ^ 2 / (Nat.factorial 2 : ℝ)| ≤ ((86098792366765640 : ℝ) / 2 ^ 48) * (2 * π * (880 / 4) * (1 / (2 * 512))) ^ 2 / (Nat.factorial 2 : ℝ) := by
    calc _ ≤ ∑ k ∈ range 881, |SG5.cR k| * ((2 * π * (880 / 4) * (1 / (2 * 512))) ^ 2 / (Nat.factorial 2 : ℝ)) := Finset.sum_le_sum fun k hk => by
          have hsr0 : 0 ≤ SG5.sR k := by unfold SGroup.sR; positivity
          rw [abs_div, abs_mul, abs_pow, abs_of_nonneg (a := 2 * π * SG5.sR k * (1 / (2 * 512))) (by positivity), abs_of_pos (a := (Nat.factorial 2 : ℝ)) (Nat.cast_pos.mpr (Nat.factorial_pos 2)), mul_div_assoc]
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 2) (by positivity)) (abs_nonneg _)
          have hsk : SG5.sR k ≤ (880 : ℝ) / 4 := by simp only [SG5, SGroup.sR, Nat.zero_add]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by have := Finset.mem_range.mp hk; omega : k ≤ 880)) (by positivity)
          have : 0 ≤ π := pi_pos.le; nlinarith only [hsk, this]
      _ = (∑ k ∈ range 881, |SG5.cR k|) * _ := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right SG5_l1 (by positivity)
  have hbt := bluestein_cert_sound (K := 881) (M := 2048) (shift := 880) (lenOut := 2048) (B := 65) (tol := 680564733841876926926749214863536422912) (cs := 256) (chunks := 8) (p := 2) (by omega) (by omega) rfl (by omega) (by norm_num) (by norm_num) (by norm_num) (fun k _ => cb_lane (by omega) (by norm_num) harp_b k) (fun k _ => cb_lane (by omega) (by norm_num) harm_b k) (fun k _ => cb_lane (by omega) (by norm_num) haip_b k) (fun k _ => cb_lane (by omega) (by norm_num) haim_b k) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrp_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrm_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcip_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcim_b d) (Nat.pow_le_pow_right (by omega) (by omega))) ha_s hL1p (fun d hd => ch2048_sound d (by omega)) (fun r hr => by rw [rotChirp_mod4 2]; exact norm_rotChirp_2 (ch2048_sound r (by omega))) (by positivity) (by positivity) ft_A_5_conv_2
  have hpi := pi_bounds
  have hpow : (2 * π * (880 / 4) * (1 / (2 * 512))) ^ 2 ≤ (2 * (3141593 / 1000000) * (880 / 4) * (1 / (2 * 512))) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith only [hpi.2]) 2
  intro r hr; refine (hbt r hr).trans ?_
  norm_num [Nat.factorial] at hpow ⊢; linarith only [hpow]
private lemma ft_A_5_u_snd_3 : ∀ k < 881, |(laneInt 80 ft_A_5_up_3 ft_A_5_um_3 k : ℝ) / 2 ^ 64 - SG5.cR k * (2 * π * SG5.sR k * (1 / (2 * 512))) ^ 3 / (Nat.factorial 3 : ℝ)| ≤ ((5959269 : ℝ) / 15625000000000000000000) := fun k hk => by
  have hap := ft_A_5_a_2; simp only [Bool.and_eq_true] at hap
  have hchk := checkEserStream_of_forall 80 64 3 55340232221128654848 28296951008113761 0 0 0 881 0 0 0 ft_A_5_up_2 ft_A_5_um_2 ft_A_5_up_3 ft_A_5_um_3 (fun r hr => by simpa using checkEserChk_sound 256 80 64 3 55340232221128654848 28296951008113761 0 0 0 4 0 881 0 0 0 _ _ _ _ ft_A_5_u_3 r (by omega) (by omega))
  have hm := mul_idx_scale_sound (by omega : 0 < 3) hchk ft_A_5_alu (u := fun r => SG5.cR r * (2 * π * SG5.sR r * (1 / (2 * 512))) ^ 2 / (Nat.factorial 2 : ℝ)) (δu := ((706122861 : ℝ) / 1000000000000000000000000)) (Mu := (2 : ℝ) ^ 62 / 2 ^ 64 + ((706122861 : ℝ) / 1000000000000000000000000)) ft_A_5_u_snd_2 (fun r hr => abs_exact_le_of_cb (by omega) (by norm_num) hap.1.1.1.1.1.1.1.1.1 hap.1.1.1.1.1.1.1.1.2 (ft_A_5_u_snd_2 r hr)) (by positivity) (by positivity) k hk
  rw [show SG5.cR k * (2 * π * SG5.sR k * (1 / (2 * 512))) ^ 3 / (Nat.factorial 3 : ℝ) = ((0 + (k : ℤ) : ℤ) : ℝ) * (2 * π * (1 / (2 * 512)) / 4) * (SG5.cR k * (2 * π * SG5.sR k * (1 / (2 * 512))) ^ 2 / (Nat.factorial 2 : ℝ)) / (3 : ℕ) by simp only [SG5, SGroup.sR, Nat.zero_add, Nat.factorial_succ, pow_succ]; push_cast; ring]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
  have hkR : (k : ℝ) ≤ 880 := by exact_mod_cast (by omega : k ≤ 880)
  norm_num; linarith only [hkR]
private lemma ft_A_5_T_3 : ∀ r < 2048, |(laneInt 80 ft_A_5_Tp_3 ft_A_5_Tm_3 r : ℝ) / 2 ^ 64 - (∑ k ∈ range 881, I ^ 3 * Complex.ofReal (SG5.cR k * (2 * π * SG5.sR k * (1 / (2 * 512))) ^ 3 / (Nat.factorial 3 : ℝ)) * Complex.exp (2 * π * I * (k : ℂ) * (r : ℂ) / ((2048 : ℕ) : ℂ))).re| ≤ ((5913169 : ℝ) / 625000000000000) := by
  have hch_bd := ch2048_bd; simp only [Bool.and_eq_true] at hch_bd
  rcases hch_bd with ⟨⟨⟨hcrp_b, hcrm_b⟩, hcip_b⟩, hcim_b⟩
  have ha_c := ft_A_5_a_3; simp only [Bool.and_eq_true] at ha_c
  rcases ha_c with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hup_b, hum_b⟩, harp_b⟩, harm_b⟩, haip_b⟩, haim_b⟩, _⟩, _⟩, hmr⟩, hmi⟩
  have hmrw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 881 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 4 0 881 _ _ _ _ _ _ hmr k (by omega) (by omega))
  have hmiw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 881 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 4 0 881 _ _ _ _ _ _ hmi k (by omega) (by omega))
  have ha_s := mul_real_chirp_sound hmrw hmiw ft_A_5_u_snd_3 (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hup_b hum_b (ft_A_5_u_snd_3 k hk)) (fun k hk => ch2048_sound k (by omega)) (fun k _ => by rw [show π * I * ((k : ℂ) ^ 2) / 2048 = (((π * ((k : ℝ) ^ 2) / 2048 : ℝ) : ℂ)) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]) (by positivity) (by positivity)
  have hL1p : ∑ k ∈ range 881, |SG5.cR k * (2 * π * SG5.sR k * (1 / (2 * 512))) ^ 3 / (Nat.factorial 3 : ℝ)| ≤ ((86098792366765640 : ℝ) / 2 ^ 48) * (2 * π * (880 / 4) * (1 / (2 * 512))) ^ 3 / (Nat.factorial 3 : ℝ) := by
    calc _ ≤ ∑ k ∈ range 881, |SG5.cR k| * ((2 * π * (880 / 4) * (1 / (2 * 512))) ^ 3 / (Nat.factorial 3 : ℝ)) := Finset.sum_le_sum fun k hk => by
          have hsr0 : 0 ≤ SG5.sR k := by unfold SGroup.sR; positivity
          rw [abs_div, abs_mul, abs_pow, abs_of_nonneg (a := 2 * π * SG5.sR k * (1 / (2 * 512))) (by positivity), abs_of_pos (a := (Nat.factorial 3 : ℝ)) (Nat.cast_pos.mpr (Nat.factorial_pos 3)), mul_div_assoc]
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 3) (by positivity)) (abs_nonneg _)
          have hsk : SG5.sR k ≤ (880 : ℝ) / 4 := by simp only [SG5, SGroup.sR, Nat.zero_add]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by have := Finset.mem_range.mp hk; omega : k ≤ 880)) (by positivity)
          have : 0 ≤ π := pi_pos.le; nlinarith only [hsk, this]
      _ = (∑ k ∈ range 881, |SG5.cR k|) * _ := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right SG5_l1 (by positivity)
  have hbt := bluestein_cert_sound (K := 881) (M := 2048) (shift := 880) (lenOut := 2048) (B := 65) (tol := 680564733841876926926749214863536422912) (cs := 256) (chunks := 8) (p := 3) (by omega) (by omega) rfl (by omega) (by norm_num) (by norm_num) (by norm_num) (fun k _ => cb_lane (by omega) (by norm_num) harp_b k) (fun k _ => cb_lane (by omega) (by norm_num) harm_b k) (fun k _ => cb_lane (by omega) (by norm_num) haip_b k) (fun k _ => cb_lane (by omega) (by norm_num) haim_b k) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrp_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrm_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcip_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcim_b d) (Nat.pow_le_pow_right (by omega) (by omega))) ha_s hL1p (fun d hd => ch2048_sound d (by omega)) (fun r hr => by rw [rotChirp_mod4 3]; exact norm_rotChirp_3 (ch2048_sound r (by omega))) (by positivity) (by positivity) ft_A_5_conv_3
  have hpi := pi_bounds
  have hpow : (2 * π * (880 / 4) * (1 / (2 * 512))) ^ 3 ≤ (2 * (3141593 / 1000000) * (880 / 4) * (1 / (2 * 512))) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith only [hpi.2]) 3
  intro r hr; refine (hbt r hr).trans ?_
  norm_num [Nat.factorial] at hpow ⊢; linarith only [hpow]
private lemma ft_A_5_u_snd_4 : ∀ k < 881, |(laneInt 80 ft_A_5_up_4 ft_A_5_um_4 k : ℝ) / 2 ^ 64 - SG5.cR k * (2 * π * SG5.sR k * (1 / (2 * 512))) ^ 4 / (Nat.factorial 4 : ℝ)| ≤ ((35169463 : ℝ) / 250000000000000000000000) := fun k hk => by
  have hap := ft_A_5_a_3; simp only [Bool.and_eq_true] at hap
  have hchk := checkEserStream_of_forall 80 64 4 55340232221128654848 28296951008113761 0 0 0 881 0 0 0 ft_A_5_up_3 ft_A_5_um_3 ft_A_5_up_4 ft_A_5_um_4 (fun r hr => by simpa using checkEserChk_sound 256 80 64 4 55340232221128654848 28296951008113761 0 0 0 4 0 881 0 0 0 _ _ _ _ ft_A_5_u_4 r (by omega) (by omega))
  have hm := mul_idx_scale_sound (by omega : 0 < 4) hchk ft_A_5_alu (u := fun r => SG5.cR r * (2 * π * SG5.sR r * (1 / (2 * 512))) ^ 3 / (Nat.factorial 3 : ℝ)) (δu := ((5959269 : ℝ) / 15625000000000000000000)) (Mu := (2 : ℝ) ^ 60 / 2 ^ 64 + ((5959269 : ℝ) / 15625000000000000000000)) ft_A_5_u_snd_3 (fun r hr => abs_exact_le_of_cb (by omega) (by norm_num) hap.1.1.1.1.1.1.1.1.1 hap.1.1.1.1.1.1.1.1.2 (ft_A_5_u_snd_3 r hr)) (by positivity) (by positivity) k hk
  rw [show SG5.cR k * (2 * π * SG5.sR k * (1 / (2 * 512))) ^ 4 / (Nat.factorial 4 : ℝ) = ((0 + (k : ℤ) : ℤ) : ℝ) * (2 * π * (1 / (2 * 512)) / 4) * (SG5.cR k * (2 * π * SG5.sR k * (1 / (2 * 512))) ^ 3 / (Nat.factorial 3 : ℝ)) / (4 : ℕ) by simp only [SG5, SGroup.sR, Nat.zero_add, Nat.factorial_succ, pow_succ]; push_cast; ring]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
  have hkR : (k : ℝ) ≤ 880 := by exact_mod_cast (by omega : k ≤ 880)
  norm_num; linarith only [hkR]
private lemma ft_A_5_T_4 : ∀ r < 2048, |(laneInt 80 ft_A_5_Tp_4 ft_A_5_Tm_4 r : ℝ) / 2 ^ 64 - (∑ k ∈ range 881, I ^ 4 * Complex.ofReal (SG5.cR k * (2 * π * SG5.sR k * (1 / (2 * 512))) ^ 4 / (Nat.factorial 4 : ℝ)) * Complex.exp (2 * π * I * (k : ℂ) * (r : ℂ) / ((2048 : ℕ) : ℂ))).re| ≤ ((30439127 : ℝ) / 10000000000000000) := by
  have hch_bd := ch2048_bd; simp only [Bool.and_eq_true] at hch_bd
  rcases hch_bd with ⟨⟨⟨hcrp_b, hcrm_b⟩, hcip_b⟩, hcim_b⟩
  have ha_c := ft_A_5_a_4; simp only [Bool.and_eq_true] at ha_c
  rcases ha_c with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hup_b, hum_b⟩, harp_b⟩, harm_b⟩, haip_b⟩, haim_b⟩, _⟩, _⟩, hmr⟩, hmi⟩
  have hmrw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 881 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 4 0 881 _ _ _ _ _ _ hmr k (by omega) (by omega))
  have hmiw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 881 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 4 0 881 _ _ _ _ _ _ hmi k (by omega) (by omega))
  have ha_s := mul_real_chirp_sound hmrw hmiw ft_A_5_u_snd_4 (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hup_b hum_b (ft_A_5_u_snd_4 k hk)) (fun k hk => ch2048_sound k (by omega)) (fun k _ => by rw [show π * I * ((k : ℂ) ^ 2) / 2048 = (((π * ((k : ℝ) ^ 2) / 2048 : ℝ) : ℂ)) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]) (by positivity) (by positivity)
  have hL1p : ∑ k ∈ range 881, |SG5.cR k * (2 * π * SG5.sR k * (1 / (2 * 512))) ^ 4 / (Nat.factorial 4 : ℝ)| ≤ ((86098792366765640 : ℝ) / 2 ^ 48) * (2 * π * (880 / 4) * (1 / (2 * 512))) ^ 4 / (Nat.factorial 4 : ℝ) := by
    calc _ ≤ ∑ k ∈ range 881, |SG5.cR k| * ((2 * π * (880 / 4) * (1 / (2 * 512))) ^ 4 / (Nat.factorial 4 : ℝ)) := Finset.sum_le_sum fun k hk => by
          have hsr0 : 0 ≤ SG5.sR k := by unfold SGroup.sR; positivity
          rw [abs_div, abs_mul, abs_pow, abs_of_nonneg (a := 2 * π * SG5.sR k * (1 / (2 * 512))) (by positivity), abs_of_pos (a := (Nat.factorial 4 : ℝ)) (Nat.cast_pos.mpr (Nat.factorial_pos 4)), mul_div_assoc]
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 4) (by positivity)) (abs_nonneg _)
          have hsk : SG5.sR k ≤ (880 : ℝ) / 4 := by simp only [SG5, SGroup.sR, Nat.zero_add]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by have := Finset.mem_range.mp hk; omega : k ≤ 880)) (by positivity)
          have : 0 ≤ π := pi_pos.le; nlinarith only [hsk, this]
      _ = (∑ k ∈ range 881, |SG5.cR k|) * _ := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right SG5_l1 (by positivity)
  have hbt := bluestein_cert_sound (K := 881) (M := 2048) (shift := 880) (lenOut := 2048) (B := 65) (tol := 680564733841876926926749214863536422912) (cs := 256) (chunks := 8) (p := 4) (by omega) (by omega) rfl (by omega) (by norm_num) (by norm_num) (by norm_num) (fun k _ => cb_lane (by omega) (by norm_num) harp_b k) (fun k _ => cb_lane (by omega) (by norm_num) harm_b k) (fun k _ => cb_lane (by omega) (by norm_num) haip_b k) (fun k _ => cb_lane (by omega) (by norm_num) haim_b k) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrp_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrm_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcip_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcim_b d) (Nat.pow_le_pow_right (by omega) (by omega))) ha_s hL1p (fun d hd => ch2048_sound d (by omega)) (fun r hr => by rw [rotChirp_mod4 4]; exact norm_rotChirp_0 (ch2048_sound r (by omega))) (by positivity) (by positivity) ft_A_5_conv_4
  have hpi := pi_bounds
  have hpow : (2 * π * (880 / 4) * (1 / (2 * 512))) ^ 4 ≤ (2 * (3141593 / 1000000) * (880 / 4) * (1 / (2 * 512))) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith only [hpi.2]) 4
  intro r hr; refine (hbt r hr).trans ?_
  norm_num [Nat.factorial] at hpow ⊢; linarith only [hpow]
private lemma ft_A_5_u_snd_5 : ∀ k < 881, |(laneInt 80 ft_A_5_up_5 ft_A_5_um_5 k : ℝ) / 2 ^ 64 - SG5.cR k * (2 * π * SG5.sR k * (1 / (2 * 512))) ^ 5 / (Nat.factorial 5 : ℝ)| ≤ ((50511133 : ℝ) / 1250000000000000000000000) := fun k hk => by
  have hap := ft_A_5_a_4; simp only [Bool.and_eq_true] at hap
  have hchk := checkEserStream_of_forall 80 64 5 73786976294838206464 28296951008113761 0 0 0 881 0 0 0 ft_A_5_up_4 ft_A_5_um_4 ft_A_5_up_5 ft_A_5_um_5 (fun r hr => by simpa using checkEserChk_sound 256 80 64 5 73786976294838206464 28296951008113761 0 0 0 4 0 881 0 0 0 _ _ _ _ ft_A_5_u_5 r (by omega) (by omega))
  have hm := mul_idx_scale_sound (by omega : 0 < 5) hchk ft_A_5_alu (u := fun r => SG5.cR r * (2 * π * SG5.sR r * (1 / (2 * 512))) ^ 4 / (Nat.factorial 4 : ℝ)) (δu := ((35169463 : ℝ) / 250000000000000000000000)) (Mu := (2 : ℝ) ^ 58 / 2 ^ 64 + ((35169463 : ℝ) / 250000000000000000000000)) ft_A_5_u_snd_4 (fun r hr => abs_exact_le_of_cb (by omega) (by norm_num) hap.1.1.1.1.1.1.1.1.1 hap.1.1.1.1.1.1.1.1.2 (ft_A_5_u_snd_4 r hr)) (by positivity) (by positivity) k hk
  rw [show SG5.cR k * (2 * π * SG5.sR k * (1 / (2 * 512))) ^ 5 / (Nat.factorial 5 : ℝ) = ((0 + (k : ℤ) : ℤ) : ℝ) * (2 * π * (1 / (2 * 512)) / 4) * (SG5.cR k * (2 * π * SG5.sR k * (1 / (2 * 512))) ^ 4 / (Nat.factorial 4 : ℝ)) / (5 : ℕ) by simp only [SG5, SGroup.sR, Nat.zero_add, Nat.factorial_succ, pow_succ]; push_cast; ring]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
  have hkR : (k : ℝ) ≤ 880 := by exact_mod_cast (by omega : k ≤ 880)
  norm_num; linarith only [hkR]
private lemma ft_A_5_T_5 : ∀ r < 2048, |(laneInt 80 ft_A_5_Tp_5 ft_A_5_Tm_5 r : ℝ) / 2 ^ 64 - (∑ k ∈ range 881, I ^ 5 * Complex.ofReal (SG5.cR k * (2 * π * SG5.sR k * (1 / (2 * 512))) ^ 5 / (Nat.factorial 5 : ℝ)) * Complex.exp (2 * π * I * (k : ℂ) * (r : ℂ) / ((2048 : ℕ) : ℂ))).re| ≤ ((203323131 : ℝ) / 250000000000000000) := by
  have hch_bd := ch2048_bd; simp only [Bool.and_eq_true] at hch_bd
  rcases hch_bd with ⟨⟨⟨hcrp_b, hcrm_b⟩, hcip_b⟩, hcim_b⟩
  have ha_c := ft_A_5_a_5; simp only [Bool.and_eq_true] at ha_c
  rcases ha_c with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hup_b, hum_b⟩, harp_b⟩, harm_b⟩, haip_b⟩, haim_b⟩, _⟩, _⟩, hmr⟩, hmi⟩
  have hmrw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 881 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 4 0 881 _ _ _ _ _ _ hmr k (by omega) (by omega))
  have hmiw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 881 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 4 0 881 _ _ _ _ _ _ hmi k (by omega) (by omega))
  have ha_s := mul_real_chirp_sound hmrw hmiw ft_A_5_u_snd_5 (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hup_b hum_b (ft_A_5_u_snd_5 k hk)) (fun k hk => ch2048_sound k (by omega)) (fun k _ => by rw [show π * I * ((k : ℂ) ^ 2) / 2048 = (((π * ((k : ℝ) ^ 2) / 2048 : ℝ) : ℂ)) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]) (by positivity) (by positivity)
  have hL1p : ∑ k ∈ range 881, |SG5.cR k * (2 * π * SG5.sR k * (1 / (2 * 512))) ^ 5 / (Nat.factorial 5 : ℝ)| ≤ ((86098792366765640 : ℝ) / 2 ^ 48) * (2 * π * (880 / 4) * (1 / (2 * 512))) ^ 5 / (Nat.factorial 5 : ℝ) := by
    calc _ ≤ ∑ k ∈ range 881, |SG5.cR k| * ((2 * π * (880 / 4) * (1 / (2 * 512))) ^ 5 / (Nat.factorial 5 : ℝ)) := Finset.sum_le_sum fun k hk => by
          have hsr0 : 0 ≤ SG5.sR k := by unfold SGroup.sR; positivity
          rw [abs_div, abs_mul, abs_pow, abs_of_nonneg (a := 2 * π * SG5.sR k * (1 / (2 * 512))) (by positivity), abs_of_pos (a := (Nat.factorial 5 : ℝ)) (Nat.cast_pos.mpr (Nat.factorial_pos 5)), mul_div_assoc]
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 5) (by positivity)) (abs_nonneg _)
          have hsk : SG5.sR k ≤ (880 : ℝ) / 4 := by simp only [SG5, SGroup.sR, Nat.zero_add]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by have := Finset.mem_range.mp hk; omega : k ≤ 880)) (by positivity)
          have : 0 ≤ π := pi_pos.le; nlinarith only [hsk, this]
      _ = (∑ k ∈ range 881, |SG5.cR k|) * _ := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right SG5_l1 (by positivity)
  have hbt := bluestein_cert_sound (K := 881) (M := 2048) (shift := 880) (lenOut := 2048) (B := 65) (tol := 680564733841876926926749214863536422912) (cs := 256) (chunks := 8) (p := 5) (by omega) (by omega) rfl (by omega) (by norm_num) (by norm_num) (by norm_num) (fun k _ => cb_lane (by omega) (by norm_num) harp_b k) (fun k _ => cb_lane (by omega) (by norm_num) harm_b k) (fun k _ => cb_lane (by omega) (by norm_num) haip_b k) (fun k _ => cb_lane (by omega) (by norm_num) haim_b k) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrp_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrm_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcip_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcim_b d) (Nat.pow_le_pow_right (by omega) (by omega))) ha_s hL1p (fun d hd => ch2048_sound d (by omega)) (fun r hr => by rw [rotChirp_mod4 5]; exact norm_rotChirp_1 (ch2048_sound r (by omega))) (by positivity) (by positivity) ft_A_5_conv_5
  have hpi := pi_bounds
  have hpow : (2 * π * (880 / 4) * (1 / (2 * 512))) ^ 5 ≤ (2 * (3141593 / 1000000) * (880 / 4) * (1 / (2 * 512))) ^ 5 := pow_le_pow_left₀ (by positivity) (by linarith only [hpi.2]) 5
  intro r hr; refine (hbt r hr).trans ?_
  norm_num [Nat.factorial] at hpow ⊢; linarith only [hpow]
private lemma ft_A_5_u_snd_6 : ∀ k < 881, |(laneInt 80 ft_A_5_up_6 ft_A_5_um_6 k : ℝ) / 2 ^ 64 - SG5.cR k * (2 * π * SG5.sR k * (1 / (2 * 512))) ^ 6 / (Nat.factorial 6 : ℝ)| ≤ ((120305217 : ℝ) / 12500000000000000000000000) := fun k hk => by
  have hap := ft_A_5_a_5; simp only [Bool.and_eq_true] at hap
  have hchk := checkEserStream_of_forall 80 64 6 73786976294838206464 28296951008113761 0 0 0 881 0 0 0 ft_A_5_up_5 ft_A_5_um_5 ft_A_5_up_6 ft_A_5_um_6 (fun r hr => by simpa using checkEserChk_sound 256 80 64 6 73786976294838206464 28296951008113761 0 0 0 4 0 881 0 0 0 _ _ _ _ ft_A_5_u_6 r (by omega) (by omega))
  have hm := mul_idx_scale_sound (by omega : 0 < 6) hchk ft_A_5_alu (u := fun r => SG5.cR r * (2 * π * SG5.sR r * (1 / (2 * 512))) ^ 5 / (Nat.factorial 5 : ℝ)) (δu := ((50511133 : ℝ) / 1250000000000000000000000)) (Mu := (2 : ℝ) ^ 56 / 2 ^ 64 + ((50511133 : ℝ) / 1250000000000000000000000)) ft_A_5_u_snd_5 (fun r hr => abs_exact_le_of_cb (by omega) (by norm_num) hap.1.1.1.1.1.1.1.1.1 hap.1.1.1.1.1.1.1.1.2 (ft_A_5_u_snd_5 r hr)) (by positivity) (by positivity) k hk
  rw [show SG5.cR k * (2 * π * SG5.sR k * (1 / (2 * 512))) ^ 6 / (Nat.factorial 6 : ℝ) = ((0 + (k : ℤ) : ℤ) : ℝ) * (2 * π * (1 / (2 * 512)) / 4) * (SG5.cR k * (2 * π * SG5.sR k * (1 / (2 * 512))) ^ 5 / (Nat.factorial 5 : ℝ)) / (6 : ℕ) by simp only [SG5, SGroup.sR, Nat.zero_add, Nat.factorial_succ, pow_succ]; push_cast; ring]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
  have hkR : (k : ℝ) ≤ 880 := by exact_mod_cast (by omega : k ≤ 880)
  norm_num; linarith only [hkR]
private lemma ft_A_5_T_6 : ∀ r < 2048, |(laneInt 80 ft_A_5_Tp_6 ft_A_5_Tm_6 r : ℝ) / 2 ^ 64 - (∑ k ∈ range 881, I ^ 6 * Complex.ofReal (SG5.cR k * (2 * π * SG5.sR k * (1 / (2 * 512))) ^ 6 / (Nat.factorial 6 : ℝ)) * Complex.exp (2 * π * I * (k : ℂ) * (r : ℂ) / ((2048 : ℕ) : ℂ))).re| ≤ ((185641137 : ℝ) / 1000000000000000000) := by
  have hch_bd := ch2048_bd; simp only [Bool.and_eq_true] at hch_bd
  rcases hch_bd with ⟨⟨⟨hcrp_b, hcrm_b⟩, hcip_b⟩, hcim_b⟩
  have ha_c := ft_A_5_a_6; simp only [Bool.and_eq_true] at ha_c
  rcases ha_c with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hup_b, hum_b⟩, harp_b⟩, harm_b⟩, haip_b⟩, haim_b⟩, _⟩, _⟩, hmr⟩, hmi⟩
  have hmrw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 881 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 4 0 881 _ _ _ _ _ _ hmr k (by omega) (by omega))
  have hmiw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 881 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 4 0 881 _ _ _ _ _ _ hmi k (by omega) (by omega))
  have ha_s := mul_real_chirp_sound hmrw hmiw ft_A_5_u_snd_6 (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hup_b hum_b (ft_A_5_u_snd_6 k hk)) (fun k hk => ch2048_sound k (by omega)) (fun k _ => by rw [show π * I * ((k : ℂ) ^ 2) / 2048 = (((π * ((k : ℝ) ^ 2) / 2048 : ℝ) : ℂ)) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]) (by positivity) (by positivity)
  have hL1p : ∑ k ∈ range 881, |SG5.cR k * (2 * π * SG5.sR k * (1 / (2 * 512))) ^ 6 / (Nat.factorial 6 : ℝ)| ≤ ((86098792366765640 : ℝ) / 2 ^ 48) * (2 * π * (880 / 4) * (1 / (2 * 512))) ^ 6 / (Nat.factorial 6 : ℝ) := by
    calc _ ≤ ∑ k ∈ range 881, |SG5.cR k| * ((2 * π * (880 / 4) * (1 / (2 * 512))) ^ 6 / (Nat.factorial 6 : ℝ)) := Finset.sum_le_sum fun k hk => by
          have hsr0 : 0 ≤ SG5.sR k := by unfold SGroup.sR; positivity
          rw [abs_div, abs_mul, abs_pow, abs_of_nonneg (a := 2 * π * SG5.sR k * (1 / (2 * 512))) (by positivity), abs_of_pos (a := (Nat.factorial 6 : ℝ)) (Nat.cast_pos.mpr (Nat.factorial_pos 6)), mul_div_assoc]
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 6) (by positivity)) (abs_nonneg _)
          have hsk : SG5.sR k ≤ (880 : ℝ) / 4 := by simp only [SG5, SGroup.sR, Nat.zero_add]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by have := Finset.mem_range.mp hk; omega : k ≤ 880)) (by positivity)
          have : 0 ≤ π := pi_pos.le; nlinarith only [hsk, this]
      _ = (∑ k ∈ range 881, |SG5.cR k|) * _ := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right SG5_l1 (by positivity)
  have hbt := bluestein_cert_sound (K := 881) (M := 2048) (shift := 880) (lenOut := 2048) (B := 65) (tol := 680564733841876926926749214863536422912) (cs := 256) (chunks := 8) (p := 6) (by omega) (by omega) rfl (by omega) (by norm_num) (by norm_num) (by norm_num) (fun k _ => cb_lane (by omega) (by norm_num) harp_b k) (fun k _ => cb_lane (by omega) (by norm_num) harm_b k) (fun k _ => cb_lane (by omega) (by norm_num) haip_b k) (fun k _ => cb_lane (by omega) (by norm_num) haim_b k) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrp_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrm_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcip_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcim_b d) (Nat.pow_le_pow_right (by omega) (by omega))) ha_s hL1p (fun d hd => ch2048_sound d (by omega)) (fun r hr => by rw [rotChirp_mod4 6]; exact norm_rotChirp_2 (ch2048_sound r (by omega))) (by positivity) (by positivity) ft_A_5_conv_6
  have hpi := pi_bounds
  have hpow : (2 * π * (880 / 4) * (1 / (2 * 512))) ^ 6 ≤ (2 * (3141593 / 1000000) * (880 / 4) * (1 / (2 * 512))) ^ 6 := pow_le_pow_left₀ (by positivity) (by linarith only [hpi.2]) 6
  intro r hr; refine (hbt r hr).trans ?_
  norm_num [Nat.factorial] at hpow ⊢; linarith only [hpow]
private lemma ft_A_5_u_snd_7 : ∀ k < 881, |(laneInt 80 ft_A_5_up_7 ft_A_5_um_7 k : ℝ) / 2 ^ 64 - SG5.cR k * (2 * π * SG5.sR k * (1 / (2 * 512))) ^ 7 / (Nat.factorial 7 : ℝ)| ≤ ((40024201 : ℝ) / 20000000000000000000000000) := fun k hk => by
  have hap := ft_A_5_a_6; simp only [Bool.and_eq_true] at hap
  have hchk := checkEserStream_of_forall 80 64 7 92233720368547758080 28296951008113761 0 0 0 881 0 0 0 ft_A_5_up_6 ft_A_5_um_6 ft_A_5_up_7 ft_A_5_um_7 (fun r hr => by simpa using checkEserChk_sound 256 80 64 7 92233720368547758080 28296951008113761 0 0 0 4 0 881 0 0 0 _ _ _ _ ft_A_5_u_7 r (by omega) (by omega))
  have hm := mul_idx_scale_sound (by omega : 0 < 7) hchk ft_A_5_alu (u := fun r => SG5.cR r * (2 * π * SG5.sR r * (1 / (2 * 512))) ^ 6 / (Nat.factorial 6 : ℝ)) (δu := ((120305217 : ℝ) / 12500000000000000000000000)) (Mu := (2 : ℝ) ^ 54 / 2 ^ 64 + ((120305217 : ℝ) / 12500000000000000000000000)) ft_A_5_u_snd_6 (fun r hr => abs_exact_le_of_cb (by omega) (by norm_num) hap.1.1.1.1.1.1.1.1.1 hap.1.1.1.1.1.1.1.1.2 (ft_A_5_u_snd_6 r hr)) (by positivity) (by positivity) k hk
  rw [show SG5.cR k * (2 * π * SG5.sR k * (1 / (2 * 512))) ^ 7 / (Nat.factorial 7 : ℝ) = ((0 + (k : ℤ) : ℤ) : ℝ) * (2 * π * (1 / (2 * 512)) / 4) * (SG5.cR k * (2 * π * SG5.sR k * (1 / (2 * 512))) ^ 6 / (Nat.factorial 6 : ℝ)) / (7 : ℕ) by simp only [SG5, SGroup.sR, Nat.zero_add, Nat.factorial_succ, pow_succ]; push_cast; ring]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
  have hkR : (k : ℝ) ≤ 880 := by exact_mod_cast (by omega : k ≤ 880)
  norm_num; linarith only [hkR]
private lemma ft_A_5_T_7 : ∀ r < 2048, |(laneInt 80 ft_A_5_Tp_7 ft_A_5_Tm_7 r : ℝ) / 2 ^ 64 - (∑ k ∈ range 881, I ^ 7 * Complex.ofReal (SG5.cR k * (2 * π * SG5.sR k * (1 / (2 * 512))) ^ 7 / (Nat.factorial 7 : ℝ)) * Complex.exp (2 * π * I * (k : ℂ) * (r : ℂ) / ((2048 : ℕ) : ℂ))).re| ≤ ((339945571 : ℝ) / 10000000000000000000) := by
  have hch_bd := ch2048_bd; simp only [Bool.and_eq_true] at hch_bd
  rcases hch_bd with ⟨⟨⟨hcrp_b, hcrm_b⟩, hcip_b⟩, hcim_b⟩
  have ha_c := ft_A_5_a_7; simp only [Bool.and_eq_true] at ha_c
  rcases ha_c with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hup_b, hum_b⟩, harp_b⟩, harm_b⟩, haip_b⟩, haim_b⟩, _⟩, _⟩, hmr⟩, hmi⟩
  have hmrw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 881 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 4 0 881 _ _ _ _ _ _ hmr k (by omega) (by omega))
  have hmiw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 881 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 4 0 881 _ _ _ _ _ _ hmi k (by omega) (by omega))
  have ha_s := mul_real_chirp_sound hmrw hmiw ft_A_5_u_snd_7 (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hup_b hum_b (ft_A_5_u_snd_7 k hk)) (fun k hk => ch2048_sound k (by omega)) (fun k _ => by rw [show π * I * ((k : ℂ) ^ 2) / 2048 = (((π * ((k : ℝ) ^ 2) / 2048 : ℝ) : ℂ)) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]) (by positivity) (by positivity)
  have hL1p : ∑ k ∈ range 881, |SG5.cR k * (2 * π * SG5.sR k * (1 / (2 * 512))) ^ 7 / (Nat.factorial 7 : ℝ)| ≤ ((86098792366765640 : ℝ) / 2 ^ 48) * (2 * π * (880 / 4) * (1 / (2 * 512))) ^ 7 / (Nat.factorial 7 : ℝ) := by
    calc _ ≤ ∑ k ∈ range 881, |SG5.cR k| * ((2 * π * (880 / 4) * (1 / (2 * 512))) ^ 7 / (Nat.factorial 7 : ℝ)) := Finset.sum_le_sum fun k hk => by
          have hsr0 : 0 ≤ SG5.sR k := by unfold SGroup.sR; positivity
          rw [abs_div, abs_mul, abs_pow, abs_of_nonneg (a := 2 * π * SG5.sR k * (1 / (2 * 512))) (by positivity), abs_of_pos (a := (Nat.factorial 7 : ℝ)) (Nat.cast_pos.mpr (Nat.factorial_pos 7)), mul_div_assoc]
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 7) (by positivity)) (abs_nonneg _)
          have hsk : SG5.sR k ≤ (880 : ℝ) / 4 := by simp only [SG5, SGroup.sR, Nat.zero_add]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by have := Finset.mem_range.mp hk; omega : k ≤ 880)) (by positivity)
          have : 0 ≤ π := pi_pos.le; nlinarith only [hsk, this]
      _ = (∑ k ∈ range 881, |SG5.cR k|) * _ := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right SG5_l1 (by positivity)
  have hbt := bluestein_cert_sound (K := 881) (M := 2048) (shift := 880) (lenOut := 2048) (B := 65) (tol := 680564733841876926926749214863536422912) (cs := 256) (chunks := 8) (p := 7) (by omega) (by omega) rfl (by omega) (by norm_num) (by norm_num) (by norm_num) (fun k _ => cb_lane (by omega) (by norm_num) harp_b k) (fun k _ => cb_lane (by omega) (by norm_num) harm_b k) (fun k _ => cb_lane (by omega) (by norm_num) haip_b k) (fun k _ => cb_lane (by omega) (by norm_num) haim_b k) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrp_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrm_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcip_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcim_b d) (Nat.pow_le_pow_right (by omega) (by omega))) ha_s hL1p (fun d hd => ch2048_sound d (by omega)) (fun r hr => by rw [rotChirp_mod4 7]; exact norm_rotChirp_3 (ch2048_sound r (by omega))) (by positivity) (by positivity) ft_A_5_conv_7
  have hpi := pi_bounds
  have hpow : (2 * π * (880 / 4) * (1 / (2 * 512))) ^ 7 ≤ (2 * (3141593 / 1000000) * (880 / 4) * (1 / (2 * 512))) ^ 7 := pow_le_pow_left₀ (by positivity) (by linarith only [hpi.2]) 7
  intro r hr; refine (hbt r hr).trans ?_
  norm_num [Nat.factorial] at hpow ⊢; linarith only [hpow]
private lemma ft_A_5_u_snd_8 : ∀ k < 881, |(laneInt 80 ft_A_5_up_8 ft_A_5_um_8 k : ℝ) / 2 ^ 64 - SG5.cR k * (2 * π * SG5.sR k * (1 / (2 * 512))) ^ 8 / (Nat.factorial 8 : ℝ)| ≤ ((47900997 : ℝ) / 125000000000000000000000000) := fun k hk => by
  have hap := ft_A_5_a_7; simp only [Bool.and_eq_true] at hap
  have hchk := checkEserStream_of_forall 80 64 8 92233720368547758080 28296951008113761 0 0 0 881 0 0 0 ft_A_5_up_7 ft_A_5_um_7 ft_A_5_up_8 ft_A_5_um_8 (fun r hr => by simpa using checkEserChk_sound 256 80 64 8 92233720368547758080 28296951008113761 0 0 0 4 0 881 0 0 0 _ _ _ _ ft_A_5_u_8 r (by omega) (by omega))
  have hm := mul_idx_scale_sound (by omega : 0 < 8) hchk ft_A_5_alu (u := fun r => SG5.cR r * (2 * π * SG5.sR r * (1 / (2 * 512))) ^ 7 / (Nat.factorial 7 : ℝ)) (δu := ((40024201 : ℝ) / 20000000000000000000000000)) (Mu := (2 : ℝ) ^ 51 / 2 ^ 64 + ((40024201 : ℝ) / 20000000000000000000000000)) ft_A_5_u_snd_7 (fun r hr => abs_exact_le_of_cb (by omega) (by norm_num) hap.1.1.1.1.1.1.1.1.1 hap.1.1.1.1.1.1.1.1.2 (ft_A_5_u_snd_7 r hr)) (by positivity) (by positivity) k hk
  rw [show SG5.cR k * (2 * π * SG5.sR k * (1 / (2 * 512))) ^ 8 / (Nat.factorial 8 : ℝ) = ((0 + (k : ℤ) : ℤ) : ℝ) * (2 * π * (1 / (2 * 512)) / 4) * (SG5.cR k * (2 * π * SG5.sR k * (1 / (2 * 512))) ^ 7 / (Nat.factorial 7 : ℝ)) / (8 : ℕ) by simp only [SG5, SGroup.sR, Nat.zero_add, Nat.factorial_succ, pow_succ]; push_cast; ring]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
  have hkR : (k : ℝ) ≤ 880 := by exact_mod_cast (by omega : k ≤ 880)
  norm_num; linarith only [hkR]
private lemma ft_A_5_T_8 : ∀ r < 2048, |(laneInt 80 ft_A_5_Tp_8 ft_A_5_Tm_8 r : ℝ) / 2 ^ 64 - (∑ k ∈ range 881, I ^ 8 * Complex.ofReal (SG5.cR k * (2 * π * SG5.sR k * (1 / (2 * 512))) ^ 8 / (Nat.factorial 8 : ℝ)) * Complex.exp (2 * π * I * (k : ℂ) * (r : ℂ) / ((2048 : ℕ) : ℂ))).re| ≤ ((559088071 : ℝ) / 100000000000000000000) := by
  have hch_bd := ch2048_bd; simp only [Bool.and_eq_true] at hch_bd
  rcases hch_bd with ⟨⟨⟨hcrp_b, hcrm_b⟩, hcip_b⟩, hcim_b⟩
  have ha_c := ft_A_5_a_8; simp only [Bool.and_eq_true] at ha_c
  rcases ha_c with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hup_b, hum_b⟩, harp_b⟩, harm_b⟩, haip_b⟩, haim_b⟩, _⟩, _⟩, hmr⟩, hmi⟩
  have hmrw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 881 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 4 0 881 _ _ _ _ _ _ hmr k (by omega) (by omega))
  have hmiw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 881 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 4 0 881 _ _ _ _ _ _ hmi k (by omega) (by omega))
  have ha_s := mul_real_chirp_sound hmrw hmiw ft_A_5_u_snd_8 (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hup_b hum_b (ft_A_5_u_snd_8 k hk)) (fun k hk => ch2048_sound k (by omega)) (fun k _ => by rw [show π * I * ((k : ℂ) ^ 2) / 2048 = (((π * ((k : ℝ) ^ 2) / 2048 : ℝ) : ℂ)) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]) (by positivity) (by positivity)
  have hL1p : ∑ k ∈ range 881, |SG5.cR k * (2 * π * SG5.sR k * (1 / (2 * 512))) ^ 8 / (Nat.factorial 8 : ℝ)| ≤ ((86098792366765640 : ℝ) / 2 ^ 48) * (2 * π * (880 / 4) * (1 / (2 * 512))) ^ 8 / (Nat.factorial 8 : ℝ) := by
    calc _ ≤ ∑ k ∈ range 881, |SG5.cR k| * ((2 * π * (880 / 4) * (1 / (2 * 512))) ^ 8 / (Nat.factorial 8 : ℝ)) := Finset.sum_le_sum fun k hk => by
          have hsr0 : 0 ≤ SG5.sR k := by unfold SGroup.sR; positivity
          rw [abs_div, abs_mul, abs_pow, abs_of_nonneg (a := 2 * π * SG5.sR k * (1 / (2 * 512))) (by positivity), abs_of_pos (a := (Nat.factorial 8 : ℝ)) (Nat.cast_pos.mpr (Nat.factorial_pos 8)), mul_div_assoc]
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 8) (by positivity)) (abs_nonneg _)
          have hsk : SG5.sR k ≤ (880 : ℝ) / 4 := by simp only [SG5, SGroup.sR, Nat.zero_add]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by have := Finset.mem_range.mp hk; omega : k ≤ 880)) (by positivity)
          have : 0 ≤ π := pi_pos.le; nlinarith only [hsk, this]
      _ = (∑ k ∈ range 881, |SG5.cR k|) * _ := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right SG5_l1 (by positivity)
  have hbt := bluestein_cert_sound (K := 881) (M := 2048) (shift := 880) (lenOut := 2048) (B := 65) (tol := 680564733841876926926749214863536422912) (cs := 256) (chunks := 8) (p := 8) (by omega) (by omega) rfl (by omega) (by norm_num) (by norm_num) (by norm_num) (fun k _ => cb_lane (by omega) (by norm_num) harp_b k) (fun k _ => cb_lane (by omega) (by norm_num) harm_b k) (fun k _ => cb_lane (by omega) (by norm_num) haip_b k) (fun k _ => cb_lane (by omega) (by norm_num) haim_b k) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrp_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrm_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcip_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcim_b d) (Nat.pow_le_pow_right (by omega) (by omega))) ha_s hL1p (fun d hd => ch2048_sound d (by omega)) (fun r hr => by rw [rotChirp_mod4 8]; exact norm_rotChirp_0 (ch2048_sound r (by omega))) (by positivity) (by positivity) ft_A_5_conv_8
  have hpi := pi_bounds
  have hpow : (2 * π * (880 / 4) * (1 / (2 * 512))) ^ 8 ≤ (2 * (3141593 / 1000000) * (880 / 4) * (1 / (2 * 512))) ^ 8 := pow_le_pow_left₀ (by positivity) (by linarith only [hpi.2]) 8
  intro r hr; refine (hbt r hr).trans ?_
  norm_num [Nat.factorial] at hpow ⊢; linarith only [hpow]
private lemma ft_A_5_u_snd_9 : ∀ k < 881, |(laneInt 80 ft_A_5_up_9 ft_A_5_um_9 k : ℝ) / 2 ^ 64 - SG5.cR k * (2 * π * SG5.sR k * (1 / (2 * 512))) ^ 9 / (Nat.factorial 9 : ℝ)| ≤ ((59319513 : ℝ) / 625000000000000000000000000) := fun k hk => by
  have hap := ft_A_5_a_8; simp only [Bool.and_eq_true] at hap
  have hchk := checkEserStream_of_forall 80 64 9 110680464442257309696 28296951008113761 0 0 0 881 0 0 0 ft_A_5_up_8 ft_A_5_um_8 ft_A_5_up_9 ft_A_5_um_9 (fun r hr => by simpa using checkEserChk_sound 256 80 64 9 110680464442257309696 28296951008113761 0 0 0 4 0 881 0 0 0 _ _ _ _ ft_A_5_u_9 r (by omega) (by omega))
  have hm := mul_idx_scale_sound (by omega : 0 < 9) hchk ft_A_5_alu (u := fun r => SG5.cR r * (2 * π * SG5.sR r * (1 / (2 * 512))) ^ 8 / (Nat.factorial 8 : ℝ)) (δu := ((47900997 : ℝ) / 125000000000000000000000000)) (Mu := (2 : ℝ) ^ 48 / 2 ^ 64 + ((47900997 : ℝ) / 125000000000000000000000000)) ft_A_5_u_snd_8 (fun r hr => abs_exact_le_of_cb (by omega) (by norm_num) hap.1.1.1.1.1.1.1.1.1 hap.1.1.1.1.1.1.1.1.2 (ft_A_5_u_snd_8 r hr)) (by positivity) (by positivity) k hk
  rw [show SG5.cR k * (2 * π * SG5.sR k * (1 / (2 * 512))) ^ 9 / (Nat.factorial 9 : ℝ) = ((0 + (k : ℤ) : ℤ) : ℝ) * (2 * π * (1 / (2 * 512)) / 4) * (SG5.cR k * (2 * π * SG5.sR k * (1 / (2 * 512))) ^ 8 / (Nat.factorial 8 : ℝ)) / (9 : ℕ) by simp only [SG5, SGroup.sR, Nat.zero_add, Nat.factorial_succ, pow_succ]; push_cast; ring]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
  have hkR : (k : ℝ) ≤ 880 := by exact_mod_cast (by omega : k ≤ 880)
  norm_num; linarith only [hkR]
private lemma ft_A_5_T_9 : ∀ r < 2048, |(laneInt 80 ft_A_5_Tp_9 ft_A_5_Tm_9 r : ℝ) / 2 ^ 64 - (∑ k ∈ range 881, I ^ 9 * Complex.ofReal (SG5.cR k * (2 * π * SG5.sR k * (1 / (2 * 512))) ^ 9 / (Nat.factorial 9 : ℝ)) * Complex.exp (2 * π * I * (k : ℂ) * (r : ℂ) / ((2048 : ℕ) : ℂ))).re| ≤ ((220087901 : ℝ) / 250000000000000000000) := by
  have hch_bd := ch2048_bd; simp only [Bool.and_eq_true] at hch_bd
  rcases hch_bd with ⟨⟨⟨hcrp_b, hcrm_b⟩, hcip_b⟩, hcim_b⟩
  have ha_c := ft_A_5_a_9; simp only [Bool.and_eq_true] at ha_c
  rcases ha_c with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hup_b, hum_b⟩, harp_b⟩, harm_b⟩, haip_b⟩, haim_b⟩, _⟩, _⟩, hmr⟩, hmi⟩
  have hmrw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 881 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 4 0 881 _ _ _ _ _ _ hmr k (by omega) (by omega))
  have hmiw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 881 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 4 0 881 _ _ _ _ _ _ hmi k (by omega) (by omega))
  have ha_s := mul_real_chirp_sound hmrw hmiw ft_A_5_u_snd_9 (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hup_b hum_b (ft_A_5_u_snd_9 k hk)) (fun k hk => ch2048_sound k (by omega)) (fun k _ => by rw [show π * I * ((k : ℂ) ^ 2) / 2048 = (((π * ((k : ℝ) ^ 2) / 2048 : ℝ) : ℂ)) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]) (by positivity) (by positivity)
  have hL1p : ∑ k ∈ range 881, |SG5.cR k * (2 * π * SG5.sR k * (1 / (2 * 512))) ^ 9 / (Nat.factorial 9 : ℝ)| ≤ ((86098792366765640 : ℝ) / 2 ^ 48) * (2 * π * (880 / 4) * (1 / (2 * 512))) ^ 9 / (Nat.factorial 9 : ℝ) := by
    calc _ ≤ ∑ k ∈ range 881, |SG5.cR k| * ((2 * π * (880 / 4) * (1 / (2 * 512))) ^ 9 / (Nat.factorial 9 : ℝ)) := Finset.sum_le_sum fun k hk => by
          have hsr0 : 0 ≤ SG5.sR k := by unfold SGroup.sR; positivity
          rw [abs_div, abs_mul, abs_pow, abs_of_nonneg (a := 2 * π * SG5.sR k * (1 / (2 * 512))) (by positivity), abs_of_pos (a := (Nat.factorial 9 : ℝ)) (Nat.cast_pos.mpr (Nat.factorial_pos 9)), mul_div_assoc]
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 9) (by positivity)) (abs_nonneg _)
          have hsk : SG5.sR k ≤ (880 : ℝ) / 4 := by simp only [SG5, SGroup.sR, Nat.zero_add]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by have := Finset.mem_range.mp hk; omega : k ≤ 880)) (by positivity)
          have : 0 ≤ π := pi_pos.le; nlinarith only [hsk, this]
      _ = (∑ k ∈ range 881, |SG5.cR k|) * _ := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right SG5_l1 (by positivity)
  have hbt := bluestein_cert_sound (K := 881) (M := 2048) (shift := 880) (lenOut := 2048) (B := 65) (tol := 680564733841876926926749214863536422912) (cs := 256) (chunks := 8) (p := 9) (by omega) (by omega) rfl (by omega) (by norm_num) (by norm_num) (by norm_num) (fun k _ => cb_lane (by omega) (by norm_num) harp_b k) (fun k _ => cb_lane (by omega) (by norm_num) harm_b k) (fun k _ => cb_lane (by omega) (by norm_num) haip_b k) (fun k _ => cb_lane (by omega) (by norm_num) haim_b k) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrp_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrm_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcip_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcim_b d) (Nat.pow_le_pow_right (by omega) (by omega))) ha_s hL1p (fun d hd => ch2048_sound d (by omega)) (fun r hr => by rw [rotChirp_mod4 9]; exact norm_rotChirp_1 (ch2048_sound r (by omega))) (by positivity) (by positivity) ft_A_5_conv_9
  have hpi := pi_bounds
  have hpow : (2 * π * (880 / 4) * (1 / (2 * 512))) ^ 9 ≤ (2 * (3141593 / 1000000) * (880 / 4) * (1 / (2 * 512))) ^ 9 := pow_le_pow_left₀ (by positivity) (by linarith only [hpi.2]) 9
  intro r hr; refine (hbt r hr).trans ?_
  norm_num [Nat.factorial] at hpow ⊢; linarith only [hpow]
private lemma ft_A_5_u_snd_10 : ∀ k < 881, |(laneInt 80 ft_A_5_up_10 ft_A_5_um_10 k : ℝ) / 2 ^ 64 - SG5.cR k * (2 * π * SG5.sR k * (1 / (2 * 512))) ^ 10 / (Nat.factorial 10 : ℝ)| ≤ ((456293279 : ℝ) / 10000000000000000000000000000) := fun k hk => by
  have hap := ft_A_5_a_9; simp only [Bool.and_eq_true] at hap
  have hchk := checkEserStream_of_forall 80 64 10 110680464442257309696 28296951008113761 0 0 0 881 0 0 0 ft_A_5_up_9 ft_A_5_um_9 ft_A_5_up_10 ft_A_5_um_10 (fun r hr => by simpa using checkEserChk_sound 256 80 64 10 110680464442257309696 28296951008113761 0 0 0 4 0 881 0 0 0 _ _ _ _ ft_A_5_u_10 r (by omega) (by omega))
  have hm := mul_idx_scale_sound (by omega : 0 < 10) hchk ft_A_5_alu (u := fun r => SG5.cR r * (2 * π * SG5.sR r * (1 / (2 * 512))) ^ 9 / (Nat.factorial 9 : ℝ)) (δu := ((59319513 : ℝ) / 625000000000000000000000000)) (Mu := (2 : ℝ) ^ 46 / 2 ^ 64 + ((59319513 : ℝ) / 625000000000000000000000000)) ft_A_5_u_snd_9 (fun r hr => abs_exact_le_of_cb (by omega) (by norm_num) hap.1.1.1.1.1.1.1.1.1 hap.1.1.1.1.1.1.1.1.2 (ft_A_5_u_snd_9 r hr)) (by positivity) (by positivity) k hk
  rw [show SG5.cR k * (2 * π * SG5.sR k * (1 / (2 * 512))) ^ 10 / (Nat.factorial 10 : ℝ) = ((0 + (k : ℤ) : ℤ) : ℝ) * (2 * π * (1 / (2 * 512)) / 4) * (SG5.cR k * (2 * π * SG5.sR k * (1 / (2 * 512))) ^ 9 / (Nat.factorial 9 : ℝ)) / (10 : ℕ) by simp only [SG5, SGroup.sR, Nat.zero_add, Nat.factorial_succ, pow_succ]; push_cast; ring]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
  have hkR : (k : ℝ) ≤ 880 := by exact_mod_cast (by omega : k ≤ 880)
  norm_num; linarith only [hkR]
private lemma ft_A_5_T_10 : ∀ r < 2048, |(laneInt 80 ft_A_5_Tp_10 ft_A_5_Tm_10 r : ℝ) / 2 ^ 64 - (∑ k ∈ range 881, I ^ 10 * Complex.ofReal (SG5.cR k * (2 * π * SG5.sR k * (1 / (2 * 512))) ^ 10 / (Nat.factorial 10 : ℝ)) * Complex.exp (2 * π * I * (k : ℂ) * (r : ℂ) / ((2048 : ℕ) : ℂ))).re| ≤ ((117994717 : ℝ) / 1000000000000000000000) := by
  have hch_bd := ch2048_bd; simp only [Bool.and_eq_true] at hch_bd
  rcases hch_bd with ⟨⟨⟨hcrp_b, hcrm_b⟩, hcip_b⟩, hcim_b⟩
  have ha_c := ft_A_5_a_10; simp only [Bool.and_eq_true] at ha_c
  rcases ha_c with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hup_b, hum_b⟩, harp_b⟩, harm_b⟩, haip_b⟩, haim_b⟩, _⟩, _⟩, hmr⟩, hmi⟩
  have hmrw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 881 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 4 0 881 _ _ _ _ _ _ hmr k (by omega) (by omega))
  have hmiw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 881 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 4 0 881 _ _ _ _ _ _ hmi k (by omega) (by omega))
  have ha_s := mul_real_chirp_sound hmrw hmiw ft_A_5_u_snd_10 (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hup_b hum_b (ft_A_5_u_snd_10 k hk)) (fun k hk => ch2048_sound k (by omega)) (fun k _ => by rw [show π * I * ((k : ℂ) ^ 2) / 2048 = (((π * ((k : ℝ) ^ 2) / 2048 : ℝ) : ℂ)) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]) (by positivity) (by positivity)
  have hL1p : ∑ k ∈ range 881, |SG5.cR k * (2 * π * SG5.sR k * (1 / (2 * 512))) ^ 10 / (Nat.factorial 10 : ℝ)| ≤ ((86098792366765640 : ℝ) / 2 ^ 48) * (2 * π * (880 / 4) * (1 / (2 * 512))) ^ 10 / (Nat.factorial 10 : ℝ) := by
    calc _ ≤ ∑ k ∈ range 881, |SG5.cR k| * ((2 * π * (880 / 4) * (1 / (2 * 512))) ^ 10 / (Nat.factorial 10 : ℝ)) := Finset.sum_le_sum fun k hk => by
          have hsr0 : 0 ≤ SG5.sR k := by unfold SGroup.sR; positivity
          rw [abs_div, abs_mul, abs_pow, abs_of_nonneg (a := 2 * π * SG5.sR k * (1 / (2 * 512))) (by positivity), abs_of_pos (a := (Nat.factorial 10 : ℝ)) (Nat.cast_pos.mpr (Nat.factorial_pos 10)), mul_div_assoc]
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 10) (by positivity)) (abs_nonneg _)
          have hsk : SG5.sR k ≤ (880 : ℝ) / 4 := by simp only [SG5, SGroup.sR, Nat.zero_add]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by have := Finset.mem_range.mp hk; omega : k ≤ 880)) (by positivity)
          have : 0 ≤ π := pi_pos.le; nlinarith only [hsk, this]
      _ = (∑ k ∈ range 881, |SG5.cR k|) * _ := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right SG5_l1 (by positivity)
  have hbt := bluestein_cert_sound (K := 881) (M := 2048) (shift := 880) (lenOut := 2048) (B := 65) (tol := 680564733841876926926749214863536422912) (cs := 256) (chunks := 8) (p := 10) (by omega) (by omega) rfl (by omega) (by norm_num) (by norm_num) (by norm_num) (fun k _ => cb_lane (by omega) (by norm_num) harp_b k) (fun k _ => cb_lane (by omega) (by norm_num) harm_b k) (fun k _ => cb_lane (by omega) (by norm_num) haip_b k) (fun k _ => cb_lane (by omega) (by norm_num) haim_b k) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrp_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrm_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcip_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcim_b d) (Nat.pow_le_pow_right (by omega) (by omega))) ha_s hL1p (fun d hd => ch2048_sound d (by omega)) (fun r hr => by rw [rotChirp_mod4 10]; exact norm_rotChirp_2 (ch2048_sound r (by omega))) (by positivity) (by positivity) ft_A_5_conv_10
  have hpi := pi_bounds
  have hpow : (2 * π * (880 / 4) * (1 / (2 * 512))) ^ 10 ≤ (2 * (3141593 / 1000000) * (880 / 4) * (1 / (2 * 512))) ^ 10 := pow_le_pow_left₀ (by positivity) (by linarith only [hpi.2]) 10
  intro r hr; refine (hbt r hr).trans ?_
  norm_num [Nat.factorial] at hpow ⊢; linarith only [hpow]
private lemma ft_A_5_u_snd_11 : ∀ k < 881, |(laneInt 80 ft_A_5_up_11 ft_A_5_um_11 k : ℝ) / 2 ^ 64 - SG5.cR k * (2 * π * SG5.sR k * (1 / (2 * 512))) ^ 11 / (Nat.factorial 11 : ℝ)| ≤ ((401299901 : ℝ) / 10000000000000000000000000000) := fun k hk => by
  have hap := ft_A_5_a_10; simp only [Bool.and_eq_true] at hap
  have hchk := checkEserStream_of_forall 80 64 11 129127208515966861312 28296951008113761 0 0 0 881 0 0 0 ft_A_5_up_10 ft_A_5_um_10 ft_A_5_up_11 ft_A_5_um_11 (fun r hr => by simpa using checkEserChk_sound 256 80 64 11 129127208515966861312 28296951008113761 0 0 0 4 0 881 0 0 0 _ _ _ _ ft_A_5_u_11 r (by omega) (by omega))
  have hm := mul_idx_scale_sound (by omega : 0 < 11) hchk ft_A_5_alu (u := fun r => SG5.cR r * (2 * π * SG5.sR r * (1 / (2 * 512))) ^ 10 / (Nat.factorial 10 : ℝ)) (δu := ((456293279 : ℝ) / 10000000000000000000000000000)) (Mu := (2 : ℝ) ^ 43 / 2 ^ 64 + ((456293279 : ℝ) / 10000000000000000000000000000)) ft_A_5_u_snd_10 (fun r hr => abs_exact_le_of_cb (by omega) (by norm_num) hap.1.1.1.1.1.1.1.1.1 hap.1.1.1.1.1.1.1.1.2 (ft_A_5_u_snd_10 r hr)) (by positivity) (by positivity) k hk
  rw [show SG5.cR k * (2 * π * SG5.sR k * (1 / (2 * 512))) ^ 11 / (Nat.factorial 11 : ℝ) = ((0 + (k : ℤ) : ℤ) : ℝ) * (2 * π * (1 / (2 * 512)) / 4) * (SG5.cR k * (2 * π * SG5.sR k * (1 / (2 * 512))) ^ 10 / (Nat.factorial 10 : ℝ)) / (11 : ℕ) by simp only [SG5, SGroup.sR, Nat.zero_add, Nat.factorial_succ, pow_succ]; push_cast; ring]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
  have hkR : (k : ℝ) ≤ 880 := by exact_mod_cast (by omega : k ≤ 880)
  norm_num; linarith only [hkR]
private lemma ft_A_5_T_11 : ∀ r < 2048, |(laneInt 80 ft_A_5_Tp_11 ft_A_5_Tm_11 r : ℝ) / 2 ^ 64 - (∑ k ∈ range 881, I ^ 11 * Complex.ofReal (SG5.cR k * (2 * π * SG5.sR k * (1 / (2 * 512))) ^ 11 / (Nat.factorial 11 : ℝ)) * Complex.exp (2 * π * I * (k : ℂ) * (r : ℂ) / ((2048 : ℕ) : ℂ))).re| ≤ ((147078863 : ℝ) / 10000000000000000000000) := by
  have hch_bd := ch2048_bd; simp only [Bool.and_eq_true] at hch_bd
  rcases hch_bd with ⟨⟨⟨hcrp_b, hcrm_b⟩, hcip_b⟩, hcim_b⟩
  have ha_c := ft_A_5_a_11; simp only [Bool.and_eq_true] at ha_c
  rcases ha_c with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hup_b, hum_b⟩, harp_b⟩, harm_b⟩, haip_b⟩, haim_b⟩, _⟩, _⟩, hmr⟩, hmi⟩
  have hmrw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 881 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 4 0 881 _ _ _ _ _ _ hmr k (by omega) (by omega))
  have hmiw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 881 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 4 0 881 _ _ _ _ _ _ hmi k (by omega) (by omega))
  have ha_s := mul_real_chirp_sound hmrw hmiw ft_A_5_u_snd_11 (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hup_b hum_b (ft_A_5_u_snd_11 k hk)) (fun k hk => ch2048_sound k (by omega)) (fun k _ => by rw [show π * I * ((k : ℂ) ^ 2) / 2048 = (((π * ((k : ℝ) ^ 2) / 2048 : ℝ) : ℂ)) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]) (by positivity) (by positivity)
  have hL1p : ∑ k ∈ range 881, |SG5.cR k * (2 * π * SG5.sR k * (1 / (2 * 512))) ^ 11 / (Nat.factorial 11 : ℝ)| ≤ ((86098792366765640 : ℝ) / 2 ^ 48) * (2 * π * (880 / 4) * (1 / (2 * 512))) ^ 11 / (Nat.factorial 11 : ℝ) := by
    calc _ ≤ ∑ k ∈ range 881, |SG5.cR k| * ((2 * π * (880 / 4) * (1 / (2 * 512))) ^ 11 / (Nat.factorial 11 : ℝ)) := Finset.sum_le_sum fun k hk => by
          have hsr0 : 0 ≤ SG5.sR k := by unfold SGroup.sR; positivity
          rw [abs_div, abs_mul, abs_pow, abs_of_nonneg (a := 2 * π * SG5.sR k * (1 / (2 * 512))) (by positivity), abs_of_pos (a := (Nat.factorial 11 : ℝ)) (Nat.cast_pos.mpr (Nat.factorial_pos 11)), mul_div_assoc]
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 11) (by positivity)) (abs_nonneg _)
          have hsk : SG5.sR k ≤ (880 : ℝ) / 4 := by simp only [SG5, SGroup.sR, Nat.zero_add]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by have := Finset.mem_range.mp hk; omega : k ≤ 880)) (by positivity)
          have : 0 ≤ π := pi_pos.le; nlinarith only [hsk, this]
      _ = (∑ k ∈ range 881, |SG5.cR k|) * _ := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right SG5_l1 (by positivity)
  have hbt := bluestein_cert_sound (K := 881) (M := 2048) (shift := 880) (lenOut := 2048) (B := 65) (tol := 680564733841876926926749214863536422912) (cs := 256) (chunks := 8) (p := 11) (by omega) (by omega) rfl (by omega) (by norm_num) (by norm_num) (by norm_num) (fun k _ => cb_lane (by omega) (by norm_num) harp_b k) (fun k _ => cb_lane (by omega) (by norm_num) harm_b k) (fun k _ => cb_lane (by omega) (by norm_num) haip_b k) (fun k _ => cb_lane (by omega) (by norm_num) haim_b k) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrp_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrm_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcip_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcim_b d) (Nat.pow_le_pow_right (by omega) (by omega))) ha_s hL1p (fun d hd => ch2048_sound d (by omega)) (fun r hr => by rw [rotChirp_mod4 11]; exact norm_rotChirp_3 (ch2048_sound r (by omega))) (by positivity) (by positivity) ft_A_5_conv_11
  have hpi := pi_bounds
  have hpow : (2 * π * (880 / 4) * (1 / (2 * 512))) ^ 11 ≤ (2 * (3141593 / 1000000) * (880 / 4) * (1 / (2 * 512))) ^ 11 := pow_le_pow_left₀ (by positivity) (by linarith only [hpi.2]) 11
  intro r hr; refine (hbt r hr).trans ?_
  norm_num [Nat.factorial] at hpow ⊢; linarith only [hpow]
private lemma ft_A_5_u_snd_12 : ∀ k < 881, |(laneInt 80 ft_A_5_up_12 ft_A_5_um_12 k : ℝ) / 2 ^ 64 - SG5.cR k * (2 * π * SG5.sR k * (1 / (2 * 512))) ^ 12 / (Nat.factorial 12 : ℝ)| ≤ ((72281309 : ℝ) / 2000000000000000000000000000) := fun k hk => by
  have hap := ft_A_5_a_11; simp only [Bool.and_eq_true] at hap
  have hchk := checkEserStream_of_forall 80 64 12 129127208515966861312 28296951008113761 0 0 0 881 0 0 0 ft_A_5_up_11 ft_A_5_um_11 ft_A_5_up_12 ft_A_5_um_12 (fun r hr => by simpa using checkEserChk_sound 256 80 64 12 129127208515966861312 28296951008113761 0 0 0 4 0 881 0 0 0 _ _ _ _ ft_A_5_u_12 r (by omega) (by omega))
  have hm := mul_idx_scale_sound (by omega : 0 < 12) hchk ft_A_5_alu (u := fun r => SG5.cR r * (2 * π * SG5.sR r * (1 / (2 * 512))) ^ 11 / (Nat.factorial 11 : ℝ)) (δu := ((401299901 : ℝ) / 10000000000000000000000000000)) (Mu := (2 : ℝ) ^ 40 / 2 ^ 64 + ((401299901 : ℝ) / 10000000000000000000000000000)) ft_A_5_u_snd_11 (fun r hr => abs_exact_le_of_cb (by omega) (by norm_num) hap.1.1.1.1.1.1.1.1.1 hap.1.1.1.1.1.1.1.1.2 (ft_A_5_u_snd_11 r hr)) (by positivity) (by positivity) k hk
  rw [show SG5.cR k * (2 * π * SG5.sR k * (1 / (2 * 512))) ^ 12 / (Nat.factorial 12 : ℝ) = ((0 + (k : ℤ) : ℤ) : ℝ) * (2 * π * (1 / (2 * 512)) / 4) * (SG5.cR k * (2 * π * SG5.sR k * (1 / (2 * 512))) ^ 11 / (Nat.factorial 11 : ℝ)) / (12 : ℕ) by simp only [SG5, SGroup.sR, Nat.zero_add, Nat.factorial_succ, pow_succ]; push_cast; ring]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
  have hkR : (k : ℝ) ≤ 880 := by exact_mod_cast (by omega : k ≤ 880)
  norm_num; linarith only [hkR]
private lemma ft_A_5_T_12 : ∀ r < 2048, |(laneInt 80 ft_A_5_Tp_12 ft_A_5_Tm_12 r : ℝ) / 2 ^ 64 - (∑ k ∈ range 881, I ^ 12 * Complex.ofReal (SG5.cR k * (2 * π * SG5.sR k * (1 / (2 * 512))) ^ 12 / (Nat.factorial 12 : ℝ)) * Complex.exp (2 * π * I * (k : ℂ) * (r : ℂ) / ((2048 : ℕ) : ℂ))).re| ≤ ((177082681 : ℝ) / 100000000000000000000000) := by
  have hch_bd := ch2048_bd; simp only [Bool.and_eq_true] at hch_bd
  rcases hch_bd with ⟨⟨⟨hcrp_b, hcrm_b⟩, hcip_b⟩, hcim_b⟩
  have ha_c := ft_A_5_a_12; simp only [Bool.and_eq_true] at ha_c
  rcases ha_c with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hup_b, hum_b⟩, harp_b⟩, harm_b⟩, haip_b⟩, haim_b⟩, _⟩, _⟩, hmr⟩, hmi⟩
  have hmrw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 881 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 4 0 881 _ _ _ _ _ _ hmr k (by omega) (by omega))
  have hmiw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 881 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 4 0 881 _ _ _ _ _ _ hmi k (by omega) (by omega))
  have ha_s := mul_real_chirp_sound hmrw hmiw ft_A_5_u_snd_12 (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hup_b hum_b (ft_A_5_u_snd_12 k hk)) (fun k hk => ch2048_sound k (by omega)) (fun k _ => by rw [show π * I * ((k : ℂ) ^ 2) / 2048 = (((π * ((k : ℝ) ^ 2) / 2048 : ℝ) : ℂ)) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]) (by positivity) (by positivity)
  have hL1p : ∑ k ∈ range 881, |SG5.cR k * (2 * π * SG5.sR k * (1 / (2 * 512))) ^ 12 / (Nat.factorial 12 : ℝ)| ≤ ((86098792366765640 : ℝ) / 2 ^ 48) * (2 * π * (880 / 4) * (1 / (2 * 512))) ^ 12 / (Nat.factorial 12 : ℝ) := by
    calc _ ≤ ∑ k ∈ range 881, |SG5.cR k| * ((2 * π * (880 / 4) * (1 / (2 * 512))) ^ 12 / (Nat.factorial 12 : ℝ)) := Finset.sum_le_sum fun k hk => by
          have hsr0 : 0 ≤ SG5.sR k := by unfold SGroup.sR; positivity
          rw [abs_div, abs_mul, abs_pow, abs_of_nonneg (a := 2 * π * SG5.sR k * (1 / (2 * 512))) (by positivity), abs_of_pos (a := (Nat.factorial 12 : ℝ)) (Nat.cast_pos.mpr (Nat.factorial_pos 12)), mul_div_assoc]
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 12) (by positivity)) (abs_nonneg _)
          have hsk : SG5.sR k ≤ (880 : ℝ) / 4 := by simp only [SG5, SGroup.sR, Nat.zero_add]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by have := Finset.mem_range.mp hk; omega : k ≤ 880)) (by positivity)
          have : 0 ≤ π := pi_pos.le; nlinarith only [hsk, this]
      _ = (∑ k ∈ range 881, |SG5.cR k|) * _ := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right SG5_l1 (by positivity)
  have hbt := bluestein_cert_sound (K := 881) (M := 2048) (shift := 880) (lenOut := 2048) (B := 65) (tol := 680564733841876926926749214863536422912) (cs := 256) (chunks := 8) (p := 12) (by omega) (by omega) rfl (by omega) (by norm_num) (by norm_num) (by norm_num) (fun k _ => cb_lane (by omega) (by norm_num) harp_b k) (fun k _ => cb_lane (by omega) (by norm_num) harm_b k) (fun k _ => cb_lane (by omega) (by norm_num) haip_b k) (fun k _ => cb_lane (by omega) (by norm_num) haim_b k) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrp_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrm_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcip_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcim_b d) (Nat.pow_le_pow_right (by omega) (by omega))) ha_s hL1p (fun d hd => ch2048_sound d (by omega)) (fun r hr => by rw [rotChirp_mod4 12]; exact norm_rotChirp_0 (ch2048_sound r (by omega))) (by positivity) (by positivity) ft_A_5_conv_12
  have hpi := pi_bounds
  have hpow : (2 * π * (880 / 4) * (1 / (2 * 512))) ^ 12 ≤ (2 * (3141593 / 1000000) * (880 / 4) * (1 / (2 * 512))) ^ 12 := pow_le_pow_left₀ (by positivity) (by linarith only [hpi.2]) 12
  intro r hr; refine (hbt r hr).trans ?_
  norm_num [Nat.factorial] at hpow ⊢; linarith only [hpow]
private lemma ft_A_5_u_snd_13 : ∀ k < 881, |(laneInt 80 ft_A_5_up_13 ft_A_5_um_13 k : ℝ) / 2 ^ 64 - SG5.cR k * (2 * π * SG5.sR k * (1 / (2 * 512))) ^ 13 / (Nat.factorial 13 : ℝ)| ≤ ((185565421 : ℝ) / 5000000000000000000000000000) := fun k hk => by
  have hap := ft_A_5_a_12; simp only [Bool.and_eq_true] at hap
  have hchk := checkEserStream_of_forall 80 64 13 147573952589676412928 28296951008113761 0 0 0 881 0 0 0 ft_A_5_up_12 ft_A_5_um_12 ft_A_5_up_13 ft_A_5_um_13 (fun r hr => by simpa using checkEserChk_sound 256 80 64 13 147573952589676412928 28296951008113761 0 0 0 4 0 881 0 0 0 _ _ _ _ ft_A_5_u_13 r (by omega) (by omega))
  have hm := mul_idx_scale_sound (by omega : 0 < 13) hchk ft_A_5_alu (u := fun r => SG5.cR r * (2 * π * SG5.sR r * (1 / (2 * 512))) ^ 12 / (Nat.factorial 12 : ℝ)) (δu := ((72281309 : ℝ) / 2000000000000000000000000000)) (Mu := (2 : ℝ) ^ 36 / 2 ^ 64 + ((72281309 : ℝ) / 2000000000000000000000000000)) ft_A_5_u_snd_12 (fun r hr => abs_exact_le_of_cb (by omega) (by norm_num) hap.1.1.1.1.1.1.1.1.1 hap.1.1.1.1.1.1.1.1.2 (ft_A_5_u_snd_12 r hr)) (by positivity) (by positivity) k hk
  rw [show SG5.cR k * (2 * π * SG5.sR k * (1 / (2 * 512))) ^ 13 / (Nat.factorial 13 : ℝ) = ((0 + (k : ℤ) : ℤ) : ℝ) * (2 * π * (1 / (2 * 512)) / 4) * (SG5.cR k * (2 * π * SG5.sR k * (1 / (2 * 512))) ^ 12 / (Nat.factorial 12 : ℝ)) / (13 : ℕ) by simp only [SG5, SGroup.sR, Nat.zero_add, Nat.factorial_succ, pow_succ]; push_cast; ring]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
  have hkR : (k : ℝ) ≤ 880 := by exact_mod_cast (by omega : k ≤ 880)
  norm_num; linarith only [hkR]
private lemma ft_A_5_T_13 : ∀ r < 2048, |(laneInt 80 ft_A_5_Tp_13 ft_A_5_Tm_13 r : ℝ) / 2 ^ 64 - (∑ k ∈ range 881, I ^ 13 * Complex.ofReal (SG5.cR k * (2 * π * SG5.sR k * (1 / (2 * 512))) ^ 13 / (Nat.factorial 13 : ℝ)) * Complex.exp (2 * π * I * (k : ℂ) * (r : ℂ) / ((2048 : ℕ) : ℂ))).re| ≤ ((386715537 : ℝ) / 1000000000000000000000000) := by
  have hch_bd := ch2048_bd; simp only [Bool.and_eq_true] at hch_bd
  rcases hch_bd with ⟨⟨⟨hcrp_b, hcrm_b⟩, hcip_b⟩, hcim_b⟩
  have ha_c := ft_A_5_a_13; simp only [Bool.and_eq_true] at ha_c
  rcases ha_c with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hup_b, hum_b⟩, harp_b⟩, harm_b⟩, haip_b⟩, haim_b⟩, _⟩, _⟩, hmr⟩, hmi⟩
  have hmrw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 881 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 4 0 881 _ _ _ _ _ _ hmr k (by omega) (by omega))
  have hmiw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 881 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 4 0 881 _ _ _ _ _ _ hmi k (by omega) (by omega))
  have ha_s := mul_real_chirp_sound hmrw hmiw ft_A_5_u_snd_13 (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hup_b hum_b (ft_A_5_u_snd_13 k hk)) (fun k hk => ch2048_sound k (by omega)) (fun k _ => by rw [show π * I * ((k : ℂ) ^ 2) / 2048 = (((π * ((k : ℝ) ^ 2) / 2048 : ℝ) : ℂ)) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]) (by positivity) (by positivity)
  have hL1p : ∑ k ∈ range 881, |SG5.cR k * (2 * π * SG5.sR k * (1 / (2 * 512))) ^ 13 / (Nat.factorial 13 : ℝ)| ≤ ((86098792366765640 : ℝ) / 2 ^ 48) * (2 * π * (880 / 4) * (1 / (2 * 512))) ^ 13 / (Nat.factorial 13 : ℝ) := by
    calc _ ≤ ∑ k ∈ range 881, |SG5.cR k| * ((2 * π * (880 / 4) * (1 / (2 * 512))) ^ 13 / (Nat.factorial 13 : ℝ)) := Finset.sum_le_sum fun k hk => by
          have hsr0 : 0 ≤ SG5.sR k := by unfold SGroup.sR; positivity
          rw [abs_div, abs_mul, abs_pow, abs_of_nonneg (a := 2 * π * SG5.sR k * (1 / (2 * 512))) (by positivity), abs_of_pos (a := (Nat.factorial 13 : ℝ)) (Nat.cast_pos.mpr (Nat.factorial_pos 13)), mul_div_assoc]
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 13) (by positivity)) (abs_nonneg _)
          have hsk : SG5.sR k ≤ (880 : ℝ) / 4 := by simp only [SG5, SGroup.sR, Nat.zero_add]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by have := Finset.mem_range.mp hk; omega : k ≤ 880)) (by positivity)
          have : 0 ≤ π := pi_pos.le; nlinarith only [hsk, this]
      _ = (∑ k ∈ range 881, |SG5.cR k|) * _ := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right SG5_l1 (by positivity)
  have hbt := bluestein_cert_sound (K := 881) (M := 2048) (shift := 880) (lenOut := 2048) (B := 65) (tol := 680564733841876926926749214863536422912) (cs := 256) (chunks := 8) (p := 13) (by omega) (by omega) rfl (by omega) (by norm_num) (by norm_num) (by norm_num) (fun k _ => cb_lane (by omega) (by norm_num) harp_b k) (fun k _ => cb_lane (by omega) (by norm_num) harm_b k) (fun k _ => cb_lane (by omega) (by norm_num) haip_b k) (fun k _ => cb_lane (by omega) (by norm_num) haim_b k) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrp_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrm_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcip_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcim_b d) (Nat.pow_le_pow_right (by omega) (by omega))) ha_s hL1p (fun d hd => ch2048_sound d (by omega)) (fun r hr => by rw [rotChirp_mod4 13]; exact norm_rotChirp_1 (ch2048_sound r (by omega))) (by positivity) (by positivity) ft_A_5_conv_13
  have hpi := pi_bounds
  have hpow : (2 * π * (880 / 4) * (1 / (2 * 512))) ^ 13 ≤ (2 * (3141593 / 1000000) * (880 / 4) * (1 / (2 * 512))) ^ 13 := pow_le_pow_left₀ (by positivity) (by linarith only [hpi.2]) 13
  intro r hr; refine (hbt r hr).trans ?_
  norm_num [Nat.factorial] at hpow ⊢; linarith only [hpow]
private lemma ft_A_5_u_snd_14 : ∀ k < 881, |(laneInt 80 ft_A_5_up_14 ft_A_5_um_14 k : ℝ) / 2 ^ 64 - SG5.cR k * (2 * π * SG5.sR k * (1 / (2 * 512))) ^ 14 / (Nat.factorial 14 : ℝ)| ≤ ((43194669 : ℝ) / 1250000000000000000000000000) := fun k hk => by
  have hap := ft_A_5_a_13; simp only [Bool.and_eq_true] at hap
  have hchk := checkEserStream_of_forall 80 64 14 147573952589676412928 28296951008113761 0 0 0 881 0 0 0 ft_A_5_up_13 ft_A_5_um_13 ft_A_5_up_14 ft_A_5_um_14 (fun r hr => by simpa using checkEserChk_sound 256 80 64 14 147573952589676412928 28296951008113761 0 0 0 4 0 881 0 0 0 _ _ _ _ ft_A_5_u_14 r (by omega) (by omega))
  have hm := mul_idx_scale_sound (by omega : 0 < 14) hchk ft_A_5_alu (u := fun r => SG5.cR r * (2 * π * SG5.sR r * (1 / (2 * 512))) ^ 13 / (Nat.factorial 13 : ℝ)) (δu := ((185565421 : ℝ) / 5000000000000000000000000000)) (Mu := (2 : ℝ) ^ 33 / 2 ^ 64 + ((185565421 : ℝ) / 5000000000000000000000000000)) ft_A_5_u_snd_13 (fun r hr => abs_exact_le_of_cb (by omega) (by norm_num) hap.1.1.1.1.1.1.1.1.1 hap.1.1.1.1.1.1.1.1.2 (ft_A_5_u_snd_13 r hr)) (by positivity) (by positivity) k hk
  rw [show SG5.cR k * (2 * π * SG5.sR k * (1 / (2 * 512))) ^ 14 / (Nat.factorial 14 : ℝ) = ((0 + (k : ℤ) : ℤ) : ℝ) * (2 * π * (1 / (2 * 512)) / 4) * (SG5.cR k * (2 * π * SG5.sR k * (1 / (2 * 512))) ^ 13 / (Nat.factorial 13 : ℝ)) / (14 : ℕ) by simp only [SG5, SGroup.sR, Nat.zero_add, Nat.factorial_succ, pow_succ]; push_cast; ring]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
  have hkR : (k : ℝ) ≤ 880 := by exact_mod_cast (by omega : k ≤ 880)
  norm_num; linarith only [hkR]
private lemma ft_A_5_T_14 : ∀ r < 2048, |(laneInt 80 ft_A_5_Tp_14 ft_A_5_Tm_14 r : ℝ) / 2 ^ 64 - (∑ k ∈ range 881, I ^ 14 * Complex.ofReal (SG5.cR k * (2 * π * SG5.sR k * (1 / (2 * 512))) ^ 14 / (Nat.factorial 14 : ℝ)) * Complex.exp (2 * π * I * (k : ℂ) * (r : ℂ) / ((2048 : ℕ) : ℂ))).re| ≤ ((59413917 : ℝ) / 250000000000000000000000) := by
  have hch_bd := ch2048_bd; simp only [Bool.and_eq_true] at hch_bd
  rcases hch_bd with ⟨⟨⟨hcrp_b, hcrm_b⟩, hcip_b⟩, hcim_b⟩
  have ha_c := ft_A_5_a_14; simp only [Bool.and_eq_true] at ha_c
  rcases ha_c with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hup_b, hum_b⟩, harp_b⟩, harm_b⟩, haip_b⟩, haim_b⟩, _⟩, _⟩, hmr⟩, hmi⟩
  have hmrw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 881 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 4 0 881 _ _ _ _ _ _ hmr k (by omega) (by omega))
  have hmiw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 881 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 4 0 881 _ _ _ _ _ _ hmi k (by omega) (by omega))
  have ha_s := mul_real_chirp_sound hmrw hmiw ft_A_5_u_snd_14 (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hup_b hum_b (ft_A_5_u_snd_14 k hk)) (fun k hk => ch2048_sound k (by omega)) (fun k _ => by rw [show π * I * ((k : ℂ) ^ 2) / 2048 = (((π * ((k : ℝ) ^ 2) / 2048 : ℝ) : ℂ)) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]) (by positivity) (by positivity)
  have hL1p : ∑ k ∈ range 881, |SG5.cR k * (2 * π * SG5.sR k * (1 / (2 * 512))) ^ 14 / (Nat.factorial 14 : ℝ)| ≤ ((86098792366765640 : ℝ) / 2 ^ 48) * (2 * π * (880 / 4) * (1 / (2 * 512))) ^ 14 / (Nat.factorial 14 : ℝ) := by
    calc _ ≤ ∑ k ∈ range 881, |SG5.cR k| * ((2 * π * (880 / 4) * (1 / (2 * 512))) ^ 14 / (Nat.factorial 14 : ℝ)) := Finset.sum_le_sum fun k hk => by
          have hsr0 : 0 ≤ SG5.sR k := by unfold SGroup.sR; positivity
          rw [abs_div, abs_mul, abs_pow, abs_of_nonneg (a := 2 * π * SG5.sR k * (1 / (2 * 512))) (by positivity), abs_of_pos (a := (Nat.factorial 14 : ℝ)) (Nat.cast_pos.mpr (Nat.factorial_pos 14)), mul_div_assoc]
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 14) (by positivity)) (abs_nonneg _)
          have hsk : SG5.sR k ≤ (880 : ℝ) / 4 := by simp only [SG5, SGroup.sR, Nat.zero_add]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by have := Finset.mem_range.mp hk; omega : k ≤ 880)) (by positivity)
          have : 0 ≤ π := pi_pos.le; nlinarith only [hsk, this]
      _ = (∑ k ∈ range 881, |SG5.cR k|) * _ := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right SG5_l1 (by positivity)
  have hbt := bluestein_cert_sound (K := 881) (M := 2048) (shift := 880) (lenOut := 2048) (B := 65) (tol := 680564733841876926926749214863536422912) (cs := 256) (chunks := 8) (p := 14) (by omega) (by omega) rfl (by omega) (by norm_num) (by norm_num) (by norm_num) (fun k _ => cb_lane (by omega) (by norm_num) harp_b k) (fun k _ => cb_lane (by omega) (by norm_num) harm_b k) (fun k _ => cb_lane (by omega) (by norm_num) haip_b k) (fun k _ => cb_lane (by omega) (by norm_num) haim_b k) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrp_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrm_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcip_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcim_b d) (Nat.pow_le_pow_right (by omega) (by omega))) ha_s hL1p (fun d hd => ch2048_sound d (by omega)) (fun r hr => by rw [rotChirp_mod4 14]; exact norm_rotChirp_2 (ch2048_sound r (by omega))) (by positivity) (by positivity) ft_A_5_conv_14
  have hpi := pi_bounds
  have hpow : (2 * π * (880 / 4) * (1 / (2 * 512))) ^ 14 ≤ (2 * (3141593 / 1000000) * (880 / 4) * (1 / (2 * 512))) ^ 14 := pow_le_pow_left₀ (by positivity) (by linarith only [hpi.2]) 14
  intro r hr; refine (hbt r hr).trans ?_
  norm_num [Nat.factorial] at hpow ⊢; linarith only [hpow]
theorem ft_A_5_sound {j : ℕ} (hj1 : 282 ≤ j) (hj2 : j < 4352) {u : ℝ} (hu : |u| ≤ 1) :
    |SG5.fourier ((j : ℝ) / 512 + u / (2 * 512)) -
      ∑ i ∈ range (14 + 1), (∑ q ∈ range (i + 1),
        (if q < 5 then (laneInt 80 (ev_A_5_EpFn q) (ev_A_5_EmFn q) (j - 282) : ℝ) / 2 ^ 64 else 0) *
        (if i - q < 15 then (laneInt 80 (ft_A_5_TpFn (i - q)) (ft_A_5_TmFn (i - q)) (j % 2048) : ℝ) / 2 ^ 64 else 0)) * u ^ i| ≤ ((1573891583 : ℝ) / 10000000000000000) := by
  have hpi := pi_bounds; have ha0 : 0 < SG5.aR := by norm_num [SG5, SGroup.aR]
  have henv := env_taylor_sound (a := SG5.aR) (η := 1 / (2 * 512)) (A := ((325967 : ℝ) / 50000000)) (B := ((187273 : ℝ) / 500000000000)) (ylo := ((563 : ℝ) / 1024)) (y0 := (j : ℝ) / 512) (mE := 4) (Ep := ev_A_5_EpFn) (Em := ev_A_5_EmFn) (δE := fun q => match q with | 0 => ((431621383 : ℝ) / 10000000000000000000) | 1 => ((142550689 : ℝ) / 500000000000000000000) | 2 => ((29584619 : ℝ) / 31250000000000000000000) | 3 => ((218268821 : ℝ) / 100000000000000000000000000) | 4 => ((110979161 : ℝ) / 2500000000000000000000000000) | _ => 0) ha0 (by positivity) (by norm_num) (by (have hjR : (282 : ℝ) ≤ j := by exact_mod_cast hj1); linarith only [hjR]) (fun x hx => by (have hjR : (j : ℝ) ≤ 4351 := by exact_mod_cast (by omega : j ≤ 4351)); (have hx0 : 0 ≤ x := by (have hj0R : (282 : ℝ) ≤ j := by exact_mod_cast hj1); linarith only [hx.1, hj0R]); (have hxb : x ≤ (4351 : ℝ) / 512 + 1 / (2 * 512) := by linarith only [hx.2, hjR]); rw [abs_of_nonneg (by positivity)]; simp only [SG5, SGroup.aR]; push_cast; nlinarith only [hxb, hx0, hpi.2, pi_pos]) (by simp only [SG5, SGroup.aR]; push_cast; linarith only [hpi.2]) (j - 282) (fun q hq => by match q with | 0 => rw [env_eq_base SG5.aR 512 282 (j - 282) j 0 (by omega)]; exact ev_A_5_E_0 (j - 282) (by omega) | 1 => rw [env_eq_base SG5.aR 512 282 (j - 282) j 1 (by omega)]; exact ev_A_5_E_1 (j - 282) (by omega) | 2 => rw [env_eq_base SG5.aR 512 282 (j - 282) j 2 (by omega)]; exact ev_A_5_E_2 (j - 282) (by omega) | 3 => rw [env_eq_base SG5.aR 512 282 (j - 282) j 3 (by omega)]; exact ev_A_5_E_3 (j - 282) (by omega) | 4 => rw [env_eq_base SG5.aR 512 282 (j - 282) j 4 (by omega)]; exact ev_A_5_E_4 (j - 282) (by omega) | _ + 5 => omega) hu
  have hecE : ecoef ((325967 : ℝ) / 50000000) ((187273 : ℝ) / 500000000000) (4 + 1) ≤ ((11589199 : ℝ) / 100000000000000000000) := by simpa using ecoef_le_of_rat ((325967 : ℚ) / 50000000) ((187273 : ℚ) / 500000000000) ((11589199 : ℚ) / 100000000000000000000) (4 + 1) (by decide +kernel)
  have hey : Real.exp (-π * (((563 : ℝ) / 1024)) ^ 2 / SG5.aR) ≤ ((17939 : ℝ) / 20000) := by
    have h := exp_pi_le (by omega : 0 < 8388608) (by positivity : 0 < 20000) c_ev_A_5_eylo; push_cast at h
    rw [show -π * (((563 : ℝ) / 1024)) ^ 2 / SG5.aR = π * ((((-316969) : ℝ) / 8388608)) by simp [SG5, SGroup.aR]; ring]; exact h
  have htrig := group_fourier_taylor (G := SG5) (Q := 512) (M := 2048) (mT := 14) (η := 1 / (2 * 512)) (smax := 880 / 4) (Tp := ft_A_5_TpFn) (Tm := ft_A_5_TmFn) (δT := fun p => match p with | 0 => ((230859467 : ℝ) / 5000000000000000) | 1 => ((195843439 : ℝ) / 5000000000000000) | 2 => ((60133629 : ℝ) / 2500000000000000) | 3 => ((5913169 : ℝ) / 625000000000000) | 4 => ((30439127 : ℝ) / 10000000000000000) | 5 => ((203323131 : ℝ) / 250000000000000000) | 6 => ((185641137 : ℝ) / 1000000000000000000) | 7 => ((339945571 : ℝ) / 10000000000000000000) | 8 => ((559088071 : ℝ) / 100000000000000000000) | 9 => ((220087901 : ℝ) / 250000000000000000000) | 10 => ((117994717 : ℝ) / 1000000000000000000000) | 11 => ((147078863 : ℝ) / 10000000000000000000000) | 12 => ((177082681 : ℝ) / 100000000000000000000000) | 13 => ((386715537 : ℝ) / 1000000000000000000000000) | 14 => ((59413917 : ℝ) / 250000000000000000000000) | _ => 0) rfl (by omega) (by norm_num [SG5]) (by norm_num [SG5]) (by positivity) (by norm_num) SG5_l1 (fun k hk => by simp only [SG5, SGroup.sR, Nat.zero_add]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by (dsimp [SG5] at hk); omega : k ≤ 880)) (by positivity)) j (fun p hp => by (have hmod : j % 2048 < 2048 := by exact Nat.mod_lt j (by omega)); match p with | 0 => exact ft_A_5_T_0 (j % 2048) hmod | 1 => exact ft_A_5_T_1 (j % 2048) hmod | 2 => exact ft_A_5_T_2 (j % 2048) hmod | 3 => exact ft_A_5_T_3 (j % 2048) hmod | 4 => exact ft_A_5_T_4 (j % 2048) hmod | 5 => exact ft_A_5_T_5 (j % 2048) hmod | 6 => exact ft_A_5_T_6 (j % 2048) hmod | 7 => exact ft_A_5_T_7 (j % 2048) hmod | 8 => exact ft_A_5_T_8 (j % 2048) hmod | 9 => exact ft_A_5_T_9 (j % 2048) hmod | 10 => exact ft_A_5_T_10 (j % 2048) hmod | 11 => exact ft_A_5_T_11 (j % 2048) hmod | 12 => exact ft_A_5_T_12 (j % 2048) hmod | 13 => exact ft_A_5_T_13 (j % 2048) hmod | 14 => exact ft_A_5_T_14 (j % 2048) hmod | _ + 15 => omega) hu
  have hfg := fourier_group_prod_err (G := SG5) (m := 14) (mE := 4) (mT := 14) (Q := 512) (M := 2048) (j := j) (t := j - 282) (η := 1 / (2 * 512)) (Emax := ∑ q ∈ range (4 + 1), (fun q => match q with | 0 => (2 : ℝ) ^ 64 / 2 ^ 64 | 1 => (2 : ℝ) ^ 53 / 2 ^ 64 | 2 => (2 : ℝ) ^ 42 / 2 ^ 64 | 3 => (2 : ℝ) ^ 31 / 2 ^ 64 | 4 => (2 : ℝ) ^ 20 / 2 ^ 64 | _ => 0) q) (Ebd := fun q => match q with | 0 => (2 : ℝ) ^ 64 / 2 ^ 64 | 1 => (2 : ℝ) ^ 53 / 2 ^ 64 | 2 => (2 : ℝ) ^ 42 / 2 ^ 64 | 3 => (2 : ℝ) ^ 31 / 2 ^ 64 | 4 => (2 : ℝ) ^ 20 / 2 ^ 64 | _ => 0) (Tbd := fun r => match r with | 0 => (2 : ℝ) ^ 72 / 2 ^ 64 | 1 => (2 : ℝ) ^ 71 / 2 ^ 64 | 2 => (2 : ℝ) ^ 69 / 2 ^ 64 | 3 => (2 : ℝ) ^ 67 / 2 ^ 64 | 4 => (2 : ℝ) ^ 65 / 2 ^ 64 | 5 => (2 : ℝ) ^ 63 / 2 ^ 64 | 6 => (2 : ℝ) ^ 60 / 2 ^ 64 | 7 => (2 : ℝ) ^ 58 / 2 ^ 64 | 8 => (2 : ℝ) ^ 55 / 2 ^ 64 | 9 => (2 : ℝ) ^ 52 / 2 ^ 64 | 10 => (2 : ℝ) ^ 48 / 2 ^ 64 | 11 => (2 : ℝ) ^ 45 / 2 ^ 64 | 12 => (2 : ℝ) ^ 42 / 2 ^ 64 | 13 => (2 : ℝ) ^ 39 / 2 ^ 64 | 14 => (2 : ℝ) ^ 35 / 2 ^ 64 | _ => 0) hu ((abs_nonneg _).trans henv) ((abs_nonneg _).trans htrig) (by simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]; norm_num) SG5_l1 henv htrig (fun q hq => by match q with | 0 => have hb := ev_A_5_bd_0; simp only [Bool.and_eq_true] at hb; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]; exact div_le_div_of_nonneg_right (cb_laneInt_abs (by omega) (by norm_num) hb.1 hb.2 _) (by positivity) | 1 => have hb := ev_A_5_bd_1; simp only [Bool.and_eq_true] at hb; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]; exact div_le_div_of_nonneg_right (cb_laneInt_abs (by omega) (by norm_num) hb.1 hb.2 _) (by positivity) | 2 => have hb := ev_A_5_bd_2; simp only [Bool.and_eq_true] at hb; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]; exact div_le_div_of_nonneg_right (cb_laneInt_abs (by omega) (by norm_num) hb.1 hb.2 _) (by positivity) | 3 => have hb := ev_A_5_bd_3; simp only [Bool.and_eq_true] at hb; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]; exact div_le_div_of_nonneg_right (cb_laneInt_abs (by omega) (by norm_num) hb.1 hb.2 _) (by positivity) | 4 => have hb := ev_A_5_bd_4; simp only [Bool.and_eq_true] at hb; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]; exact div_le_div_of_nonneg_right (cb_laneInt_abs (by omega) (by norm_num) hb.1 hb.2 _) (by positivity) | _ + 5 => omega) (fun r hr => by match r with | 0 => have hb := ft_A_5_a_0; simp only [Bool.and_eq_true] at hb; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]; exact div_le_div_of_nonneg_right (cb_laneInt_abs (by omega) (by norm_num) hb.1.1.1.2 hb.1.1.2 _) (by positivity) | 1 => have hb := ft_A_5_a_1; simp only [Bool.and_eq_true] at hb; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]; exact div_le_div_of_nonneg_right (cb_laneInt_abs (by omega) (by norm_num) hb.1.1.1.2 hb.1.1.2 _) (by positivity) | 2 => have hb := ft_A_5_a_2; simp only [Bool.and_eq_true] at hb; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]; exact div_le_div_of_nonneg_right (cb_laneInt_abs (by omega) (by norm_num) hb.1.1.1.2 hb.1.1.2 _) (by positivity) | 3 => have hb := ft_A_5_a_3; simp only [Bool.and_eq_true] at hb; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]; exact div_le_div_of_nonneg_right (cb_laneInt_abs (by omega) (by norm_num) hb.1.1.1.2 hb.1.1.2 _) (by positivity) | 4 => have hb := ft_A_5_a_4; simp only [Bool.and_eq_true] at hb; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]; exact div_le_div_of_nonneg_right (cb_laneInt_abs (by omega) (by norm_num) hb.1.1.1.2 hb.1.1.2 _) (by positivity) | 5 => have hb := ft_A_5_a_5; simp only [Bool.and_eq_true] at hb; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]; exact div_le_div_of_nonneg_right (cb_laneInt_abs (by omega) (by norm_num) hb.1.1.1.2 hb.1.1.2 _) (by positivity) | 6 => have hb := ft_A_5_a_6; simp only [Bool.and_eq_true] at hb; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]; exact div_le_div_of_nonneg_right (cb_laneInt_abs (by omega) (by norm_num) hb.1.1.1.2 hb.1.1.2 _) (by positivity) | 7 => have hb := ft_A_5_a_7; simp only [Bool.and_eq_true] at hb; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]; exact div_le_div_of_nonneg_right (cb_laneInt_abs (by omega) (by norm_num) hb.1.1.1.2 hb.1.1.2 _) (by positivity) | 8 => have hb := ft_A_5_a_8; simp only [Bool.and_eq_true] at hb; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]; exact div_le_div_of_nonneg_right (cb_laneInt_abs (by omega) (by norm_num) hb.1.1.1.2 hb.1.1.2 _) (by positivity) | 9 => have hb := ft_A_5_a_9; simp only [Bool.and_eq_true] at hb; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]; exact div_le_div_of_nonneg_right (cb_laneInt_abs (by omega) (by norm_num) hb.1.1.1.2 hb.1.1.2 _) (by positivity) | 10 => have hb := ft_A_5_a_10; simp only [Bool.and_eq_true] at hb; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]; exact div_le_div_of_nonneg_right (cb_laneInt_abs (by omega) (by norm_num) hb.1.1.1.2 hb.1.1.2 _) (by positivity) | 11 => have hb := ft_A_5_a_11; simp only [Bool.and_eq_true] at hb; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]; exact div_le_div_of_nonneg_right (cb_laneInt_abs (by omega) (by norm_num) hb.1.1.1.2 hb.1.1.2 _) (by positivity) | 12 => have hb := ft_A_5_a_12; simp only [Bool.and_eq_true] at hb; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]; exact div_le_div_of_nonneg_right (cb_laneInt_abs (by omega) (by norm_num) hb.1.1.1.2 hb.1.1.2 _) (by positivity) | 13 => have hb := ft_A_5_a_13; simp only [Bool.and_eq_true] at hb; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]; exact div_le_div_of_nonneg_right (cb_laneInt_abs (by omega) (by norm_num) hb.1.1.1.2 hb.1.1.2 _) (by positivity) | 14 => have hb := ft_A_5_a_14; simp only [Bool.and_eq_true] at hb; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]; exact div_le_div_of_nonneg_right (cb_laneInt_abs (by omega) (by norm_num) hb.1.1.1.2 hb.1.1.2 _) (by positivity) | _ + 15 => omega) le_rfl
  rw [show u / (2 * (512 : ℝ)) = 1 / (2 * 512) * u by ring]
  refine hfg.trans ?_
  have hpowT : (2 * π * (880 / 4) * (1 / (2 * 512))) ^ (14 + 1) ≤ (2 * (3141593 / 1000000) * (880 / 4) * (1 / (2 * 512))) ^ (14 + 1) := pow_le_pow_left₀ (by positivity) (by linarith only [hpi.2]) (14 + 1)
  have hsq_le : 2 / Real.sqrt SG5.aR ≤ (13043817825332782212 + 1 : ℝ) / 2 ^ 64 := by linarith only [(abs_le.mp isq_5_near).1]
  have hprod1 : 2 / Real.sqrt SG5.aR * Real.exp (-π * (((563 : ℝ) / 1024)) ^ 2 / SG5.aR) ≤ ((13043817825332782212 + 1 : ℝ) / 2 ^ 64) * ((17939 : ℝ) / 20000) := mul_le_mul hsq_le hey (Real.exp_nonneg _) (by positivity)
  have hprod2 : 2 / Real.sqrt SG5.aR * Real.exp (-π * (((563 : ℝ) / 1024)) ^ 2 / SG5.aR) * ecoef ((325967 : ℝ) / 50000000) ((187273 : ℝ) / 500000000000) (4 + 1) ≤ ((13043817825332782212 + 1 : ℝ) / 2 ^ 64) * ((17939 : ℝ) / 20000) * ((11589199 : ℝ) / 100000000000000000000) := mul_le_mul hprod1 hecE (ecoef_nonneg (by norm_num) (by norm_num) (4 + 1)) (by positivity)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [Nat.factorial] at hpowT hprod2 ⊢; linarith only [hpowT, hprod2]

end SignUnc.Swar
