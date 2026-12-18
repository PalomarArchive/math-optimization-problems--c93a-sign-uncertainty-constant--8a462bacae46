module

public import SignUnc.SwarUpperBase
public import SUCert.SwarEnv_A_8
public import SUCert.SwarFt_A_8_0
public import SUCert.SwarEnv_A_9
public import SUCert.SwarFt_A_9_0
import SignUnc.SwarUpperFt_A_3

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

noncomputable def ev_A_8_EpFn : ℕ → ℕ | 0 => ev_A_8_Ep_0 | 1 => ev_A_8_Ep_1 | 2 => ev_A_8_Ep_2 | 3 => ev_A_8_Ep_3 | _ => 0
noncomputable def ev_A_8_EmFn : ℕ → ℕ | 0 => ev_A_8_Em_0 | 1 => ev_A_8_Em_1 | 2 => ev_A_8_Em_2 | 3 => ev_A_8_Em_3 | _ => 0
noncomputable def ft_A_8_TpFn : ℕ → ℕ | 0 => ft_A_8_Tp_0 | 1 => ft_A_8_Tp_1 | 2 => ft_A_8_Tp_2 | 3 => ft_A_8_Tp_3 | 4 => ft_A_8_Tp_4 | 5 => ft_A_8_Tp_5 | 6 => ft_A_8_Tp_6 | _ => 0
noncomputable def ft_A_8_TmFn : ℕ → ℕ | 0 => ft_A_8_Tm_0 | 1 => ft_A_8_Tm_1 | 2 => ft_A_8_Tm_2 | 3 => ft_A_8_Tm_3 | 4 => ft_A_8_Tm_4 | 5 => ft_A_8_Tm_5 | 6 => ft_A_8_Tm_6 | _ => 0
private lemma ev_A_8_E_0 : ∀ k < 7910, |(laneInt 80 ev_A_8_Ep_0 ev_A_8_Em_0 k : ℝ) / 2 ^ 64 - 2 / Real.sqrt SG8.aR * Real.exp (-π * (1 / SG8.aR) * (((282 + k : ℤ) : ℝ) / 512) ^ 2) * ecoef ((((282 + k : ℤ) : ℝ)) * (-2 * π * (1 / SG8.aR) * (1 / (2 * 512)) / 512)) (-π * (1 / SG8.aR) * (1 / (2 * 512)) ^ 2) 0| ≤ ((576500667 : ℝ) / 10000000000000000000) := by
  have hrec := ev_A_8_rec; simp only [Bool.and_eq_true, beq_iff_eq] at hrec
  rcases hrec with ⟨⟨⟨⟨he0e, hd0e⟩, hdchk⟩, hechk⟩, hscchk⟩
  have he0 := exp_pi_near (by omega : 0 < 4194304) c_ev_A_8_e0
  have hd0 := exp_pi_near (by omega : 0 < 16777216) c_ev_A_8_d0
  have hw := exp_pi_near (by omega : 0 < 8388608) c_ev_A_8_w
  have hdw := checkScaleConstW_of_forall 80 80 18446737165275540529 0 64 36893488147419103232 7909 _ 0 _ 0 (fun k hk => by simpa using checkScaleConstChk_sound 256 80 80 18446737165275540529 0 64 36893488147419103232 31 0 7909 _ 0 _ 0 hdchk k (by omega) (by omega))
  have hew := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 7909 _ 0 _ 0 _ 0 (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 31 0 7909 _ 0 _ 0 _ 0 hechk k (by omega) (by omega))
  have hsc := checkScaleConstW_of_forall 80 80 4611686018427387904 0 64 36893488147419103232 7910 _ 0 _ 0 (fun k hk => by simpa using checkScaleConstChk_sound 256 80 80 4611686018427387904 0 64 36893488147419103232 31 0 7910 _ 0 _ 0 hscchk k (by omega) (by omega))
  have her := exp_rec_cert_sound (W := 80) (P := 64) (N := 7909) (tol := 36893488147419103232) (c := 1 / SG8.aR) (y0 := 282 / 512) (Δ := 1 / 512) (e0 := 16 / 2 ^ 64) (ew := 16 / 2 ^ 64) (by norm_num [SG8, SGroup.aR]) (by norm_num) (by norm_num) (by positivity) (by positivity) (by rw [he0e]; convert he0 using 3; simp [SG8, SGroup.aR]; ring) (by rw [hd0e]; convert hd0 using 3; simp [SG8, SGroup.aR]; ring) (by convert hw using 3; simp [SG8, SGroup.aR]; ring) hdw hew (by norm_num) (by norm_num)
  have hisq := isq_8_near
  have ha0 : 0 < SG8.aR := by norm_num [SG8, SGroup.aR]
  have hMc : |2 / Real.sqrt SG8.aR| ≤ (4611686018427387904 + 1 : ℝ) / 2 ^ 64 := by rw [abs_of_pos (by positivity)]; linarith only [(abs_le.mp hisq).1]
  have hss := scale_const_stream_sound hsc (by simpa using hisq) hMc (x := fun k => Real.exp (-π * (1 / SG8.aR) * ((282 : ℝ) / 512 + k * (1 / 512)) ^ 2)) (δx := 16 / 2 ^ 64 + (7909 : ℝ) * (2 * (16 / 2 ^ 64 + (7909 : ℝ) * (2 * (16 / 2 ^ 64) + (36893488147419103232 : ℝ) / 2 ^ 128)) + (36893488147419103232 : ℝ) / 2 ^ 128)) (fun k hk => by have h := her k (by omega); simp only [laneInt, lane_zero, Nat.cast_zero, sub_zero] at h ⊢; exact h.trans (by (have hkR : (k : ℝ) ≤ 7909 := by exact_mod_cast (by omega : k ≤ 7909)); push_cast; linarith only [hkR])) (by positivity) (by positivity)
  intro k hk; have hs := hss k hk; simp only [ev_A_8_Em_0, laneInt, lane_zero, Nat.cast_zero, sub_zero] at hs ⊢
  have hex1 : |Real.exp (-π * (1 / SG8.aR) * ((282 : ℝ) / 512 + k * (1 / 512)) ^ 2)| ≤ 1 := by rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.mpr (by rw [show -π * (1 / SG8.aR) * ((282 : ℝ) / 512 + k * (1 / 512)) ^ 2 = -(π * (1 / SG8.aR) * ((282 : ℝ) / 512 + k * (1 / 512)) ^ 2) by ring]; exact neg_nonpos.mpr (by positivity))
  simp only [ecoef_zero, mul_one, Int.cast_add, Int.cast_natCast, Int.cast_ofNat, show ((282 : ℝ) + k) / 512 = (282 : ℝ) / 512 + k * (1 / 512) by ring]
  exact hs.trans (by push_cast; linarith only [hex1])
private lemma ev_A_8_al : |(((0 : ℤ) - 3454217652358 : ℤ) : ℝ) / 2 ^ 64 - (-2 * π * (1 / SG8.aR) * (1 / (2 * 512)) / 512)| ≤ 16 / 2 ^ 64 := by have h := pi_mul_near (by omega : 0 < 16777216) c_ev_A_8_al; convert h using 2; simp [SG8, SGroup.aR]; ring
private lemma ev_A_8_tb : |(((0 : ℤ) - 1727108826179 : ℤ) : ℝ) / 2 ^ 64 - 2 * (-π * (1 / SG8.aR) * (1 / (2 * 512)) ^ 2)| ≤ 16 / 2 ^ 64 := by have h := pi_mul_near (by omega : 0 < 33554432) c_ev_A_8_tb; convert h using 2; simp [SG8, SGroup.aR]; ring
private lemma ev_A_8_E_1 : ∀ k < 7910, |(laneInt 80 ev_A_8_Ep_1 ev_A_8_Em_1 k : ℝ) / 2 ^ 64 - 2 / Real.sqrt SG8.aR * Real.exp (-π * (1 / SG8.aR) * (((282 + k : ℤ) : ℝ) / 512) ^ 2) * ecoef ((((282 + k : ℤ) : ℝ)) * (-2 * π * (1 / SG8.aR) * (1 / (2 * 512)) / 512)) (-π * (1 / SG8.aR) * (1 / (2 * 512)) ^ 2) 1| ≤ ((22549887 : ℝ) / 250000000000000000000) := fun k hk => by
  have hb0 := ev_A_8_bd_0; simp only [Bool.and_eq_true] at hb0
  have hchk := checkEserStream_of_forall 80 64 1 36893488147419103232 0 3454217652358 0 0 7910 282 0 0 ev_A_8_Ep_0 0 ev_A_8_Ep_1 ev_A_8_Em_1 (fun r hr => by simpa using checkEserChk_sound 256 80 64 1 36893488147419103232 0 3454217652358 0 0 31 0 7910 282 0 0 _ _ _ _ ev_A_8_eser_1 r (by omega) (by omega))
  have hm := mul_idx_scale_sound (by omega : 0 < 1) hchk ev_A_8_al (u := fun r => 2 / Real.sqrt SG8.aR * Real.exp (-π * (1 / SG8.aR) * (((282 + r : ℤ) : ℝ) / 512) ^ 2)) (δu := ((576500667 : ℝ) / 10000000000000000000)) (Mu := (2 : ℝ) ^ 62 / 2 ^ 64 + ((576500667 : ℝ) / 10000000000000000000)) (fun r hr => by simpa [ev_A_8_Em_0, ecoef_zero] using ev_A_8_E_0 r hr) (fun r hr => abs_exact_le_of_cb (by omega) (by norm_num) hb0.1 hb0.2 (by simpa [ecoef_zero] using ev_A_8_E_0 r hr)) (by positivity) (by positivity) k hk
  rw [show 2 / Real.sqrt SG8.aR * Real.exp (-π * (1 / SG8.aR) * (((282 + k : ℤ) : ℝ) / 512) ^ 2) * ecoef ((((282 + k : ℤ) : ℝ)) * (-2 * π * (1 / SG8.aR) * (1 / (2 * 512)) / 512)) (-π * (1 / SG8.aR) * (1 / (2 * 512)) ^ 2) 1 = (((282 + k : ℤ) : ℝ)) * (-2 * π * (1 / SG8.aR) * (1 / (2 * 512)) / 512) * (2 / Real.sqrt SG8.aR * Real.exp (-π * (1 / SG8.aR) * (((282 + k : ℤ) : ℝ) / 512) ^ 2)) / (1 : ℕ) by simp [ecoef]; ring]
  refine hm.trans ?_
  have hkR : (k : ℝ) ≤ 7909 := by exact_mod_cast (by omega : k ≤ 7909)
  simp only [Int.cast_add, Int.cast_ofNat, Int.cast_natCast, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (282 : ℝ) + k)]
  norm_num; linarith only [hkR]
private lemma ev_A_8_E_2 : ∀ k < 7910, |(laneInt 80 ev_A_8_Ep_2 ev_A_8_Em_2 k : ℝ) / 2 ^ 64 - 2 / Real.sqrt SG8.aR * Real.exp (-π * (1 / SG8.aR) * (((282 + k : ℤ) : ℝ) / 512) ^ 2) * ecoef ((((282 + k : ℤ) : ℝ)) * (-2 * π * (1 / SG8.aR) * (1 / (2 * 512)) / 512)) (-π * (1 / SG8.aR) * (1 / (2 * 512)) ^ 2) 2| ≤ ((144503961 : ℝ) / 2000000000000000000000000) := fun k hk => by
  have hb0 := ev_A_8_bd_0; have hb1 := ev_A_8_bd_1; simp only [Bool.and_eq_true] at hb0 hb1
  have hchk := checkEserStream_of_forall 80 64 2 36893488147419103232 0 3454217652358 0 1727108826179 7910 282 ev_A_8_Ep_0 ev_A_8_Em_0 ev_A_8_Ep_1 ev_A_8_Em_1 ev_A_8_Ep_2 ev_A_8_Em_2 (fun r hr => by simpa using checkEserChk_sound 256 80 64 2 36893488147419103232 0 3454217652358 0 1727108826179 31 0 7910 282 _ _ _ _ _ _ ev_A_8_eser_2 r (by omega) (by omega))
  have hm := eser_step_sound (p := 0) hchk ev_A_8_al ev_A_8_tb (base := fun r => 2 / Real.sqrt SG8.aR * Real.exp (-π * (1 / SG8.aR) * (((282 + r : ℤ) : ℝ) / 512) ^ 2)) (δ0 := ((576500667 : ℝ) / 10000000000000000000)) (δ1 := ((22549887 : ℝ) / 250000000000000000000)) (M0 := (2 : ℝ) ^ 62 / 2 ^ 64 + ((576500667 : ℝ) / 10000000000000000000)) (M1 := (2 : ℝ) ^ 50 / 2 ^ 64 + ((22549887 : ℝ) / 250000000000000000000)) ev_A_8_E_0 ev_A_8_E_1 (fun r hr => abs_exact_le_of_cb (by omega) (by norm_num) hb0.1 hb0.2 (ev_A_8_E_0 r hr)) (fun r hr => abs_exact_le_of_cb (by omega) (by norm_num) hb1.1 hb1.2 (ev_A_8_E_1 r hr)) (by positivity) (by positivity) (by positivity) (by positivity) k hk
  refine hm.trans ?_
  have hkR : (k : ℝ) ≤ 7909 := by exact_mod_cast (by omega : k ≤ 7909)
  simp only [Int.cast_add, Int.cast_ofNat, Int.cast_natCast, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (282 : ℝ) + k)]
  norm_num; linarith only [hkR]
private lemma ev_A_8_E_3 : ∀ k < 7910, |(laneInt 80 ev_A_8_Ep_3 ev_A_8_Em_3 k : ℝ) / 2 ^ 64 - 2 / Real.sqrt SG8.aR * Real.exp (-π * (1 / SG8.aR) * (((282 + k : ℤ) : ℝ) / 512) ^ 2) * ecoef ((((282 + k : ℤ) : ℝ)) * (-2 * π * (1 / SG8.aR) * (1 / (2 * 512)) / 512)) (-π * (1 / SG8.aR) * (1 / (2 * 512)) ^ 2) 3| ≤ ((470089739 : ℝ) / 5000000000000000000000000000) := fun k hk => by
  have hb0 := ev_A_8_bd_1; have hb1 := ev_A_8_bd_2; simp only [Bool.and_eq_true] at hb0 hb1
  have hchk := checkEserStream_of_forall 80 64 3 55340232221128654848 0 3454217652358 0 1727108826179 7910 282 ev_A_8_Ep_1 ev_A_8_Em_1 ev_A_8_Ep_2 ev_A_8_Em_2 ev_A_8_Ep_3 ev_A_8_Em_3 (fun r hr => by simpa using checkEserChk_sound 256 80 64 3 55340232221128654848 0 3454217652358 0 1727108826179 31 0 7910 282 _ _ _ _ _ _ ev_A_8_eser_3 r (by omega) (by omega))
  have hm := eser_step_sound (p := 1) hchk ev_A_8_al ev_A_8_tb (base := fun r => 2 / Real.sqrt SG8.aR * Real.exp (-π * (1 / SG8.aR) * (((282 + r : ℤ) : ℝ) / 512) ^ 2)) (δ0 := ((22549887 : ℝ) / 250000000000000000000)) (δ1 := ((144503961 : ℝ) / 2000000000000000000000000)) (M0 := (2 : ℝ) ^ 50 / 2 ^ 64 + ((22549887 : ℝ) / 250000000000000000000)) (M1 := (2 : ℝ) ^ 38 / 2 ^ 64 + ((144503961 : ℝ) / 2000000000000000000000000)) ev_A_8_E_1 ev_A_8_E_2 (fun r hr => abs_exact_le_of_cb (by omega) (by norm_num) hb0.1 hb0.2 (ev_A_8_E_1 r hr)) (fun r hr => abs_exact_le_of_cb (by omega) (by norm_num) hb1.1 hb1.2 (ev_A_8_E_2 r hr)) (by positivity) (by positivity) (by positivity) (by positivity) k hk
  refine hm.trans ?_
  have hkR : (k : ℝ) ≤ 7909 := by exact_mod_cast (by omega : k ≤ 7909)
  simp only [Int.cast_add, Int.cast_ofNat, Int.cast_natCast, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (282 : ℝ) + k)]
  norm_num; linarith only [hkR]
private lemma ft_A_8_alu : |(((14148475504056881 : ℤ) - 0 : ℤ) : ℝ) / 2 ^ 64 - (2 * π * (1 / (2 * 512)) / 8)| ≤ 16 / 2 ^ 64 := by have h := pi_mul_near (by omega : 0 < 4096) c_ft_A_8_alu; convert h using 2; ring
private lemma ft_A_8_u_snd_0 : ∀ k < 193, |(laneInt 80 ft_A_8_up_0 ft_A_8_um_0 k : ℝ) / 2 ^ 64 - SG8.cR k * (2 * π * SG8.sR k * (1 / (2 * 512))) ^ 0 / (Nat.factorial 0 : ℝ)| ≤ 0 := fun k _ => by
  simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one, ft_A_8_up_0, ft_A_8_um_0]
  rw [laneInt_shiftLeft_16 (fun r => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) g8_cp_bd r) (Nat.pow_le_pow_right (by omega) (by omega))) (fun r => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) g8_cm_bd r) (Nat.pow_le_pow_right (by omega) (by omega))), SGroup.cR]
  dsimp only [SG8]; rw [sub_self, abs_zero]
private lemma ft_A_8_T_0 : ∀ r < 4096, |(laneInt 80 ft_A_8_Tp_0 ft_A_8_Tm_0 r : ℝ) / 2 ^ 64 - (∑ k ∈ range 193, I ^ 0 * Complex.ofReal (SG8.cR k * (2 * π * SG8.sR k * (1 / (2 * 512))) ^ 0 / (Nat.factorial 0 : ℝ)) * Complex.exp (2 * π * I * (k : ℂ) * (r : ℂ) / ((4096 : ℕ) : ℂ))).re| ≤ ((69319313 : ℝ) / 2000000000000000) := by
  have hch_bd := ch4096_bd; simp only [Bool.and_eq_true] at hch_bd
  rcases hch_bd with ⟨⟨⟨hcrp_b, hcrm_b⟩, hcip_b⟩, hcim_b⟩
  have ha_c := ft_A_8_a_0; simp only [Bool.and_eq_true] at ha_c
  rcases ha_c with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hup_b, hum_b⟩, harp_b⟩, harm_b⟩, haip_b⟩, haim_b⟩, _⟩, _⟩, hmr⟩, hmi⟩
  have hmrw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 193 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 1 0 193 _ _ _ _ _ _ hmr k (by omega) (by omega))
  have hmiw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 193 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 1 0 193 _ _ _ _ _ _ hmi k (by omega) (by omega))
  have ha_s := mul_real_chirp_sound hmrw hmiw ft_A_8_u_snd_0 (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hup_b hum_b (ft_A_8_u_snd_0 k hk)) (fun k hk => ch4096_sound k (by omega)) (fun k _ => by rw [show π * I * ((k : ℂ) ^ 2) / 4096 = (((π * ((k : ℝ) ^ 2) / 4096 : ℝ) : ℂ)) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]) (by positivity) (by positivity)
  have hL1p : ∑ k ∈ range 193, |SG8.cR k * (2 * π * SG8.sR k * (1 / (2 * 512))) ^ 0 / (Nat.factorial 0 : ℝ)| ≤ ((12269035980733486 : ℝ) / 2 ^ 48) * (2 * π * (192 / 8) * (1 / (2 * 512))) ^ 0 / (Nat.factorial 0 : ℝ) := by
    calc _ ≤ ∑ k ∈ range 193, |SG8.cR k| * ((2 * π * (192 / 8) * (1 / (2 * 512))) ^ 0 / (Nat.factorial 0 : ℝ)) := Finset.sum_le_sum fun k hk => by
          have hsr0 : 0 ≤ SG8.sR k := by unfold SGroup.sR; positivity
          rw [abs_div, abs_mul, abs_pow, abs_of_nonneg (a := 2 * π * SG8.sR k * (1 / (2 * 512))) (by positivity), abs_of_pos (a := (Nat.factorial 0 : ℝ)) (Nat.cast_pos.mpr (Nat.factorial_pos 0)), mul_div_assoc]
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 0) (by positivity)) (abs_nonneg _)
          have hsk : SG8.sR k ≤ (192 : ℝ) / 8 := by simp only [SG8, SGroup.sR, Nat.zero_add]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by have := Finset.mem_range.mp hk; omega : k ≤ 192)) (by positivity)
          have : 0 ≤ π := pi_pos.le; nlinarith only [hsk, this]
      _ = (∑ k ∈ range 193, |SG8.cR k|) * _ := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right SG8_l1 (by positivity)
  have hbt := bluestein_cert_sound (K := 193) (M := 4096) (shift := 192) (lenOut := 4096) (B := 65) (tol := 680564733841876926926749214863536422912) (cs := 256) (chunks := 16) (p := 0) (by omega) (by omega) rfl (by omega) (by norm_num) (by norm_num) (by norm_num) (fun k _ => cb_lane (by omega) (by norm_num) harp_b k) (fun k _ => cb_lane (by omega) (by norm_num) harm_b k) (fun k _ => cb_lane (by omega) (by norm_num) haip_b k) (fun k _ => cb_lane (by omega) (by norm_num) haim_b k) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrp_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrm_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcip_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcim_b d) (Nat.pow_le_pow_right (by omega) (by omega))) ha_s hL1p (fun d hd => ch4096_sound d (by omega)) (fun r hr => by rw [rotChirp_mod4 0]; exact norm_rotChirp_0 (ch4096_sound r (by omega))) (by positivity) (by positivity) ft_A_8_conv_0
  intro r hr; refine (hbt r hr).trans ?_; norm_num [Nat.factorial]
private lemma ft_A_8_u_snd_1 : ∀ k < 193, |(laneInt 80 ft_A_8_up_1 ft_A_8_um_1 k : ℝ) / 2 ^ 64 - SG8.cR k * (2 * π * SG8.sR k * (1 / (2 * 512))) ^ 1 / (Nat.factorial 1 : ℝ)| ≤ ((83320937 : ℝ) / 500000000000000000000000) := fun k hk => by
  have hap := ft_A_8_a_0; simp only [Bool.and_eq_true] at hap
  have hchk := checkEserStream_of_forall 80 64 1 36893488147419103232 14148475504056881 0 0 0 193 0 0 0 ft_A_8_up_0 ft_A_8_um_0 ft_A_8_up_1 ft_A_8_um_1 (fun r hr => by simpa using checkEserChk_sound 256 80 64 1 36893488147419103232 14148475504056881 0 0 0 1 0 193 0 0 0 _ _ _ _ ft_A_8_u_1 r (by omega) (by omega))
  have hm := mul_idx_scale_sound (by omega : 0 < 1) hchk ft_A_8_alu (u := fun r => SG8.cR r * (2 * π * SG8.sR r * (1 / (2 * 512))) ^ 0 / (Nat.factorial 0 : ℝ)) (δu := 0) (Mu := (2 : ℝ) ^ 64 / 2 ^ 64 + 0) ft_A_8_u_snd_0 (fun r hr => abs_exact_le_of_cb (by omega) (by norm_num) hap.1.1.1.1.1.1.1.1.1 hap.1.1.1.1.1.1.1.1.2 (ft_A_8_u_snd_0 r hr)) (by positivity) (by positivity) k hk
  rw [show SG8.cR k * (2 * π * SG8.sR k * (1 / (2 * 512))) ^ 1 / (Nat.factorial 1 : ℝ) = ((0 + (k : ℤ) : ℤ) : ℝ) * (2 * π * (1 / (2 * 512)) / 8) * (SG8.cR k * (2 * π * SG8.sR k * (1 / (2 * 512))) ^ 0 / (Nat.factorial 0 : ℝ)) / (1 : ℕ) by simp only [SG8, SGroup.sR, Nat.zero_add, Nat.factorial_succ, pow_succ]; push_cast; ring]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
  have hkR : (k : ℝ) ≤ 192 := by exact_mod_cast (by omega : k ≤ 192)
  norm_num; linarith only [hkR]
private lemma ft_A_8_T_1 : ∀ r < 4096, |(laneInt 80 ft_A_8_Tp_1 ft_A_8_Tm_1 r : ℝ) / 2 ^ 64 - (∑ k ∈ range 193, I ^ 1 * Complex.ofReal (SG8.cR k * (2 * π * SG8.sR k * (1 / (2 * 512))) ^ 1 / (Nat.factorial 1 : ℝ)) * Complex.exp (2 * π * I * (k : ℂ) * (r : ℂ) / ((4096 : ℕ) : ℂ))).re| ≤ ((308036321 : ℝ) / 100000000000000000) := by
  have hch_bd := ch4096_bd; simp only [Bool.and_eq_true] at hch_bd
  rcases hch_bd with ⟨⟨⟨hcrp_b, hcrm_b⟩, hcip_b⟩, hcim_b⟩
  have ha_c := ft_A_8_a_1; simp only [Bool.and_eq_true] at ha_c
  rcases ha_c with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hup_b, hum_b⟩, harp_b⟩, harm_b⟩, haip_b⟩, haim_b⟩, _⟩, _⟩, hmr⟩, hmi⟩
  have hmrw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 193 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 1 0 193 _ _ _ _ _ _ hmr k (by omega) (by omega))
  have hmiw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 193 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 1 0 193 _ _ _ _ _ _ hmi k (by omega) (by omega))
  have ha_s := mul_real_chirp_sound hmrw hmiw ft_A_8_u_snd_1 (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hup_b hum_b (ft_A_8_u_snd_1 k hk)) (fun k hk => ch4096_sound k (by omega)) (fun k _ => by rw [show π * I * ((k : ℂ) ^ 2) / 4096 = (((π * ((k : ℝ) ^ 2) / 4096 : ℝ) : ℂ)) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]) (by positivity) (by positivity)
  have hL1p : ∑ k ∈ range 193, |SG8.cR k * (2 * π * SG8.sR k * (1 / (2 * 512))) ^ 1 / (Nat.factorial 1 : ℝ)| ≤ ((12269035980733486 : ℝ) / 2 ^ 48) * (2 * π * (192 / 8) * (1 / (2 * 512))) ^ 1 / (Nat.factorial 1 : ℝ) := by
    calc _ ≤ ∑ k ∈ range 193, |SG8.cR k| * ((2 * π * (192 / 8) * (1 / (2 * 512))) ^ 1 / (Nat.factorial 1 : ℝ)) := Finset.sum_le_sum fun k hk => by
          have hsr0 : 0 ≤ SG8.sR k := by unfold SGroup.sR; positivity
          rw [abs_div, abs_mul, abs_pow, abs_of_nonneg (a := 2 * π * SG8.sR k * (1 / (2 * 512))) (by positivity), abs_of_pos (a := (Nat.factorial 1 : ℝ)) (Nat.cast_pos.mpr (Nat.factorial_pos 1)), mul_div_assoc]
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 1) (by positivity)) (abs_nonneg _)
          have hsk : SG8.sR k ≤ (192 : ℝ) / 8 := by simp only [SG8, SGroup.sR, Nat.zero_add]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by have := Finset.mem_range.mp hk; omega : k ≤ 192)) (by positivity)
          have : 0 ≤ π := pi_pos.le; nlinarith only [hsk, this]
      _ = (∑ k ∈ range 193, |SG8.cR k|) * _ := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right SG8_l1 (by positivity)
  have hbt := bluestein_cert_sound (K := 193) (M := 4096) (shift := 192) (lenOut := 4096) (B := 65) (tol := 680564733841876926926749214863536422912) (cs := 256) (chunks := 16) (p := 1) (by omega) (by omega) rfl (by omega) (by norm_num) (by norm_num) (by norm_num) (fun k _ => cb_lane (by omega) (by norm_num) harp_b k) (fun k _ => cb_lane (by omega) (by norm_num) harm_b k) (fun k _ => cb_lane (by omega) (by norm_num) haip_b k) (fun k _ => cb_lane (by omega) (by norm_num) haim_b k) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrp_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrm_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcip_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcim_b d) (Nat.pow_le_pow_right (by omega) (by omega))) ha_s hL1p (fun d hd => ch4096_sound d (by omega)) (fun r hr => by rw [rotChirp_mod4 1]; exact norm_rotChirp_1 (ch4096_sound r (by omega))) (by positivity) (by positivity) ft_A_8_conv_1
  have hpi := pi_bounds
  have hpow : (2 * π * (192 / 8) * (1 / (2 * 512))) ^ 1 ≤ (2 * (3141593 / 1000000) * (192 / 8) * (1 / (2 * 512))) ^ 1 := pow_le_pow_left₀ (by positivity) (by linarith only [hpi.2]) 1
  intro r hr; refine (hbt r hr).trans ?_
  norm_num [Nat.factorial] at hpow ⊢; linarith only [hpow]
private lemma ft_A_8_u_snd_2 : ∀ k < 193, |(laneInt 80 ft_A_8_up_2 ft_A_8_um_2 k : ℝ) / 2 ^ 64 - SG8.cR k * (2 * π * SG8.sR k * (1 / (2 * 512))) ^ 2 / (Nat.factorial 2 : ℝ)| ≤ ((87642007 : ℝ) / 5000000000000000000000000) := fun k hk => by
  have hap := ft_A_8_a_1; simp only [Bool.and_eq_true] at hap
  have hchk := checkEserStream_of_forall 80 64 2 36893488147419103232 14148475504056881 0 0 0 193 0 0 0 ft_A_8_up_1 ft_A_8_um_1 ft_A_8_up_2 ft_A_8_um_2 (fun r hr => by simpa using checkEserChk_sound 256 80 64 2 36893488147419103232 14148475504056881 0 0 0 1 0 193 0 0 0 _ _ _ _ ft_A_8_u_2 r (by omega) (by omega))
  have hm := mul_idx_scale_sound (by omega : 0 < 2) hchk ft_A_8_alu (u := fun r => SG8.cR r * (2 * π * SG8.sR r * (1 / (2 * 512))) ^ 1 / (Nat.factorial 1 : ℝ)) (δu := ((83320937 : ℝ) / 500000000000000000000000)) (Mu := (2 : ℝ) ^ 60 / 2 ^ 64 + ((83320937 : ℝ) / 500000000000000000000000)) ft_A_8_u_snd_1 (fun r hr => abs_exact_le_of_cb (by omega) (by norm_num) hap.1.1.1.1.1.1.1.1.1 hap.1.1.1.1.1.1.1.1.2 (ft_A_8_u_snd_1 r hr)) (by positivity) (by positivity) k hk
  rw [show SG8.cR k * (2 * π * SG8.sR k * (1 / (2 * 512))) ^ 2 / (Nat.factorial 2 : ℝ) = ((0 + (k : ℤ) : ℤ) : ℝ) * (2 * π * (1 / (2 * 512)) / 8) * (SG8.cR k * (2 * π * SG8.sR k * (1 / (2 * 512))) ^ 1 / (Nat.factorial 1 : ℝ)) / (2 : ℕ) by simp only [SG8, SGroup.sR, Nat.zero_add, Nat.factorial_succ, pow_succ]; push_cast; ring]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
  have hkR : (k : ℝ) ≤ 192 := by exact_mod_cast (by omega : k ≤ 192)
  norm_num; linarith only [hkR]
private lemma ft_A_8_T_2 : ∀ r < 4096, |(laneInt 80 ft_A_8_Tp_2 ft_A_8_Tm_2 r : ℝ) / 2 ^ 64 - (∑ k ∈ range 193, I ^ 2 * Complex.ofReal (SG8.cR k * (2 * π * SG8.sR k * (1 / (2 * 512))) ^ 2 / (Nat.factorial 2 : ℝ)) * Complex.exp (2 * π * I * (k : ℂ) * (r : ℂ) / ((4096 : ℕ) : ℂ))).re| ≤ ((10223133 : ℝ) / 62500000000000000) := by
  have hch_bd := ch4096_bd; simp only [Bool.and_eq_true] at hch_bd
  rcases hch_bd with ⟨⟨⟨hcrp_b, hcrm_b⟩, hcip_b⟩, hcim_b⟩
  have ha_c := ft_A_8_a_2; simp only [Bool.and_eq_true] at ha_c
  rcases ha_c with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hup_b, hum_b⟩, harp_b⟩, harm_b⟩, haip_b⟩, haim_b⟩, _⟩, _⟩, hmr⟩, hmi⟩
  have hmrw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 193 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 1 0 193 _ _ _ _ _ _ hmr k (by omega) (by omega))
  have hmiw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 193 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 1 0 193 _ _ _ _ _ _ hmi k (by omega) (by omega))
  have ha_s := mul_real_chirp_sound hmrw hmiw ft_A_8_u_snd_2 (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hup_b hum_b (ft_A_8_u_snd_2 k hk)) (fun k hk => ch4096_sound k (by omega)) (fun k _ => by rw [show π * I * ((k : ℂ) ^ 2) / 4096 = (((π * ((k : ℝ) ^ 2) / 4096 : ℝ) : ℂ)) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]) (by positivity) (by positivity)
  have hL1p : ∑ k ∈ range 193, |SG8.cR k * (2 * π * SG8.sR k * (1 / (2 * 512))) ^ 2 / (Nat.factorial 2 : ℝ)| ≤ ((12269035980733486 : ℝ) / 2 ^ 48) * (2 * π * (192 / 8) * (1 / (2 * 512))) ^ 2 / (Nat.factorial 2 : ℝ) := by
    calc _ ≤ ∑ k ∈ range 193, |SG8.cR k| * ((2 * π * (192 / 8) * (1 / (2 * 512))) ^ 2 / (Nat.factorial 2 : ℝ)) := Finset.sum_le_sum fun k hk => by
          have hsr0 : 0 ≤ SG8.sR k := by unfold SGroup.sR; positivity
          rw [abs_div, abs_mul, abs_pow, abs_of_nonneg (a := 2 * π * SG8.sR k * (1 / (2 * 512))) (by positivity), abs_of_pos (a := (Nat.factorial 2 : ℝ)) (Nat.cast_pos.mpr (Nat.factorial_pos 2)), mul_div_assoc]
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 2) (by positivity)) (abs_nonneg _)
          have hsk : SG8.sR k ≤ (192 : ℝ) / 8 := by simp only [SG8, SGroup.sR, Nat.zero_add]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by have := Finset.mem_range.mp hk; omega : k ≤ 192)) (by positivity)
          have : 0 ≤ π := pi_pos.le; nlinarith only [hsk, this]
      _ = (∑ k ∈ range 193, |SG8.cR k|) * _ := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right SG8_l1 (by positivity)
  have hbt := bluestein_cert_sound (K := 193) (M := 4096) (shift := 192) (lenOut := 4096) (B := 65) (tol := 680564733841876926926749214863536422912) (cs := 256) (chunks := 16) (p := 2) (by omega) (by omega) rfl (by omega) (by norm_num) (by norm_num) (by norm_num) (fun k _ => cb_lane (by omega) (by norm_num) harp_b k) (fun k _ => cb_lane (by omega) (by norm_num) harm_b k) (fun k _ => cb_lane (by omega) (by norm_num) haip_b k) (fun k _ => cb_lane (by omega) (by norm_num) haim_b k) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrp_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrm_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcip_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcim_b d) (Nat.pow_le_pow_right (by omega) (by omega))) ha_s hL1p (fun d hd => ch4096_sound d (by omega)) (fun r hr => by rw [rotChirp_mod4 2]; exact norm_rotChirp_2 (ch4096_sound r (by omega))) (by positivity) (by positivity) ft_A_8_conv_2
  have hpi := pi_bounds
  have hpow : (2 * π * (192 / 8) * (1 / (2 * 512))) ^ 2 ≤ (2 * (3141593 / 1000000) * (192 / 8) * (1 / (2 * 512))) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith only [hpi.2]) 2
  intro r hr; refine (hbt r hr).trans ?_
  norm_num [Nat.factorial] at hpow ⊢; linarith only [hpow]
private lemma ft_A_8_u_snd_3 : ∀ k < 193, |(laneInt 80 ft_A_8_up_3 ft_A_8_um_3 k : ℝ) / 2 ^ 64 - SG8.cR k * (2 * π * SG8.sR k * (1 / (2 * 512))) ^ 3 / (Nat.factorial 3 : ℝ)| ≤ ((25576343 : ℝ) / 25000000000000000000000000) := fun k hk => by
  have hap := ft_A_8_a_2; simp only [Bool.and_eq_true] at hap
  have hchk := checkEserStream_of_forall 80 64 3 55340232221128654848 14148475504056881 0 0 0 193 0 0 0 ft_A_8_up_2 ft_A_8_um_2 ft_A_8_up_3 ft_A_8_um_3 (fun r hr => by simpa using checkEserChk_sound 256 80 64 3 55340232221128654848 14148475504056881 0 0 0 1 0 193 0 0 0 _ _ _ _ ft_A_8_u_3 r (by omega) (by omega))
  have hm := mul_idx_scale_sound (by omega : 0 < 3) hchk ft_A_8_alu (u := fun r => SG8.cR r * (2 * π * SG8.sR r * (1 / (2 * 512))) ^ 2 / (Nat.factorial 2 : ℝ)) (δu := ((87642007 : ℝ) / 5000000000000000000000000)) (Mu := (2 : ℝ) ^ 55 / 2 ^ 64 + ((87642007 : ℝ) / 5000000000000000000000000)) ft_A_8_u_snd_2 (fun r hr => abs_exact_le_of_cb (by omega) (by norm_num) hap.1.1.1.1.1.1.1.1.1 hap.1.1.1.1.1.1.1.1.2 (ft_A_8_u_snd_2 r hr)) (by positivity) (by positivity) k hk
  rw [show SG8.cR k * (2 * π * SG8.sR k * (1 / (2 * 512))) ^ 3 / (Nat.factorial 3 : ℝ) = ((0 + (k : ℤ) : ℤ) : ℝ) * (2 * π * (1 / (2 * 512)) / 8) * (SG8.cR k * (2 * π * SG8.sR k * (1 / (2 * 512))) ^ 2 / (Nat.factorial 2 : ℝ)) / (3 : ℕ) by simp only [SG8, SGroup.sR, Nat.zero_add, Nat.factorial_succ, pow_succ]; push_cast; ring]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
  have hkR : (k : ℝ) ≤ 192 := by exact_mod_cast (by omega : k ≤ 192)
  norm_num; linarith only [hkR]
private lemma ft_A_8_T_3 : ∀ r < 4096, |(laneInt 80 ft_A_8_Tp_3 ft_A_8_Tm_3 r : ℝ) / 2 ^ 64 - (∑ k ∈ range 193, I ^ 3 * Complex.ofReal (SG8.cR k * (2 * π * SG8.sR k * (1 / (2 * 512))) ^ 3 / (Nat.factorial 3 : ℝ)) * Complex.exp (2 * π * I * (k : ℂ) * (r : ℂ) / ((4096 : ℕ) : ℂ))).re| ≤ ((2879007 : ℝ) / 400000000000000000) := by
  have hch_bd := ch4096_bd; simp only [Bool.and_eq_true] at hch_bd
  rcases hch_bd with ⟨⟨⟨hcrp_b, hcrm_b⟩, hcip_b⟩, hcim_b⟩
  have ha_c := ft_A_8_a_3; simp only [Bool.and_eq_true] at ha_c
  rcases ha_c with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hup_b, hum_b⟩, harp_b⟩, harm_b⟩, haip_b⟩, haim_b⟩, _⟩, _⟩, hmr⟩, hmi⟩
  have hmrw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 193 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 1 0 193 _ _ _ _ _ _ hmr k (by omega) (by omega))
  have hmiw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 193 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 1 0 193 _ _ _ _ _ _ hmi k (by omega) (by omega))
  have ha_s := mul_real_chirp_sound hmrw hmiw ft_A_8_u_snd_3 (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hup_b hum_b (ft_A_8_u_snd_3 k hk)) (fun k hk => ch4096_sound k (by omega)) (fun k _ => by rw [show π * I * ((k : ℂ) ^ 2) / 4096 = (((π * ((k : ℝ) ^ 2) / 4096 : ℝ) : ℂ)) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]) (by positivity) (by positivity)
  have hL1p : ∑ k ∈ range 193, |SG8.cR k * (2 * π * SG8.sR k * (1 / (2 * 512))) ^ 3 / (Nat.factorial 3 : ℝ)| ≤ ((12269035980733486 : ℝ) / 2 ^ 48) * (2 * π * (192 / 8) * (1 / (2 * 512))) ^ 3 / (Nat.factorial 3 : ℝ) := by
    calc _ ≤ ∑ k ∈ range 193, |SG8.cR k| * ((2 * π * (192 / 8) * (1 / (2 * 512))) ^ 3 / (Nat.factorial 3 : ℝ)) := Finset.sum_le_sum fun k hk => by
          have hsr0 : 0 ≤ SG8.sR k := by unfold SGroup.sR; positivity
          rw [abs_div, abs_mul, abs_pow, abs_of_nonneg (a := 2 * π * SG8.sR k * (1 / (2 * 512))) (by positivity), abs_of_pos (a := (Nat.factorial 3 : ℝ)) (Nat.cast_pos.mpr (Nat.factorial_pos 3)), mul_div_assoc]
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 3) (by positivity)) (abs_nonneg _)
          have hsk : SG8.sR k ≤ (192 : ℝ) / 8 := by simp only [SG8, SGroup.sR, Nat.zero_add]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by have := Finset.mem_range.mp hk; omega : k ≤ 192)) (by positivity)
          have : 0 ≤ π := pi_pos.le; nlinarith only [hsk, this]
      _ = (∑ k ∈ range 193, |SG8.cR k|) * _ := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right SG8_l1 (by positivity)
  have hbt := bluestein_cert_sound (K := 193) (M := 4096) (shift := 192) (lenOut := 4096) (B := 65) (tol := 680564733841876926926749214863536422912) (cs := 256) (chunks := 16) (p := 3) (by omega) (by omega) rfl (by omega) (by norm_num) (by norm_num) (by norm_num) (fun k _ => cb_lane (by omega) (by norm_num) harp_b k) (fun k _ => cb_lane (by omega) (by norm_num) harm_b k) (fun k _ => cb_lane (by omega) (by norm_num) haip_b k) (fun k _ => cb_lane (by omega) (by norm_num) haim_b k) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrp_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrm_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcip_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcim_b d) (Nat.pow_le_pow_right (by omega) (by omega))) ha_s hL1p (fun d hd => ch4096_sound d (by omega)) (fun r hr => by rw [rotChirp_mod4 3]; exact norm_rotChirp_3 (ch4096_sound r (by omega))) (by positivity) (by positivity) ft_A_8_conv_3
  have hpi := pi_bounds
  have hpow : (2 * π * (192 / 8) * (1 / (2 * 512))) ^ 3 ≤ (2 * (3141593 / 1000000) * (192 / 8) * (1 / (2 * 512))) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith only [hpi.2]) 3
  intro r hr; refine (hbt r hr).trans ?_
  norm_num [Nat.factorial] at hpow ⊢; linarith only [hpow]
private lemma ft_A_8_u_snd_4 : ∀ k < 193, |(laneInt 80 ft_A_8_up_4 ft_A_8_um_4 k : ℝ) / 2 ^ 64 - SG8.cR k * (2 * π * SG8.sR k * (1 / (2 * 512))) ^ 4 / (Nat.factorial 4 : ℝ)| ≤ ((101078693 : ℝ) / 1250000000000000000000000000) := fun k hk => by
  have hap := ft_A_8_a_3; simp only [Bool.and_eq_true] at hap
  have hchk := checkEserStream_of_forall 80 64 4 55340232221128654848 14148475504056881 0 0 0 193 0 0 0 ft_A_8_up_3 ft_A_8_um_3 ft_A_8_up_4 ft_A_8_um_4 (fun r hr => by simpa using checkEserChk_sound 256 80 64 4 55340232221128654848 14148475504056881 0 0 0 1 0 193 0 0 0 _ _ _ _ ft_A_8_u_4 r (by omega) (by omega))
  have hm := mul_idx_scale_sound (by omega : 0 < 4) hchk ft_A_8_alu (u := fun r => SG8.cR r * (2 * π * SG8.sR r * (1 / (2 * 512))) ^ 3 / (Nat.factorial 3 : ℝ)) (δu := ((25576343 : ℝ) / 25000000000000000000000000)) (Mu := (2 : ℝ) ^ 50 / 2 ^ 64 + ((25576343 : ℝ) / 25000000000000000000000000)) ft_A_8_u_snd_3 (fun r hr => abs_exact_le_of_cb (by omega) (by norm_num) hap.1.1.1.1.1.1.1.1.1 hap.1.1.1.1.1.1.1.1.2 (ft_A_8_u_snd_3 r hr)) (by positivity) (by positivity) k hk
  rw [show SG8.cR k * (2 * π * SG8.sR k * (1 / (2 * 512))) ^ 4 / (Nat.factorial 4 : ℝ) = ((0 + (k : ℤ) : ℤ) : ℝ) * (2 * π * (1 / (2 * 512)) / 8) * (SG8.cR k * (2 * π * SG8.sR k * (1 / (2 * 512))) ^ 3 / (Nat.factorial 3 : ℝ)) / (4 : ℕ) by simp only [SG8, SGroup.sR, Nat.zero_add, Nat.factorial_succ, pow_succ]; push_cast; ring]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
  have hkR : (k : ℝ) ≤ 192 := by exact_mod_cast (by omega : k ≤ 192)
  norm_num; linarith only [hkR]
private lemma ft_A_8_T_4 : ∀ r < 4096, |(laneInt 80 ft_A_8_Tp_4 ft_A_8_Tm_4 r : ℝ) / 2 ^ 64 - (∑ k ∈ range 193, I ^ 4 * Complex.ofReal (SG8.cR k * (2 * π * SG8.sR k * (1 / (2 * 512))) ^ 4 / (Nat.factorial 4 : ℝ)) * Complex.exp (2 * π * I * (k : ℂ) * (r : ℂ) / ((4096 : ℕ) : ℂ))).re| ≤ ((234149669 : ℝ) / 1000000000000000000000) := by
  have hch_bd := ch4096_bd; simp only [Bool.and_eq_true] at hch_bd
  rcases hch_bd with ⟨⟨⟨hcrp_b, hcrm_b⟩, hcip_b⟩, hcim_b⟩
  have ha_c := ft_A_8_a_4; simp only [Bool.and_eq_true] at ha_c
  rcases ha_c with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hup_b, hum_b⟩, harp_b⟩, harm_b⟩, haip_b⟩, haim_b⟩, _⟩, _⟩, hmr⟩, hmi⟩
  have hmrw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 193 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 1 0 193 _ _ _ _ _ _ hmr k (by omega) (by omega))
  have hmiw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 193 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 1 0 193 _ _ _ _ _ _ hmi k (by omega) (by omega))
  have ha_s := mul_real_chirp_sound hmrw hmiw ft_A_8_u_snd_4 (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hup_b hum_b (ft_A_8_u_snd_4 k hk)) (fun k hk => ch4096_sound k (by omega)) (fun k _ => by rw [show π * I * ((k : ℂ) ^ 2) / 4096 = (((π * ((k : ℝ) ^ 2) / 4096 : ℝ) : ℂ)) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]) (by positivity) (by positivity)
  have hL1p : ∑ k ∈ range 193, |SG8.cR k * (2 * π * SG8.sR k * (1 / (2 * 512))) ^ 4 / (Nat.factorial 4 : ℝ)| ≤ ((12269035980733486 : ℝ) / 2 ^ 48) * (2 * π * (192 / 8) * (1 / (2 * 512))) ^ 4 / (Nat.factorial 4 : ℝ) := by
    calc _ ≤ ∑ k ∈ range 193, |SG8.cR k| * ((2 * π * (192 / 8) * (1 / (2 * 512))) ^ 4 / (Nat.factorial 4 : ℝ)) := Finset.sum_le_sum fun k hk => by
          have hsr0 : 0 ≤ SG8.sR k := by unfold SGroup.sR; positivity
          rw [abs_div, abs_mul, abs_pow, abs_of_nonneg (a := 2 * π * SG8.sR k * (1 / (2 * 512))) (by positivity), abs_of_pos (a := (Nat.factorial 4 : ℝ)) (Nat.cast_pos.mpr (Nat.factorial_pos 4)), mul_div_assoc]
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 4) (by positivity)) (abs_nonneg _)
          have hsk : SG8.sR k ≤ (192 : ℝ) / 8 := by simp only [SG8, SGroup.sR, Nat.zero_add]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by have := Finset.mem_range.mp hk; omega : k ≤ 192)) (by positivity)
          have : 0 ≤ π := pi_pos.le; nlinarith only [hsk, this]
      _ = (∑ k ∈ range 193, |SG8.cR k|) * _ := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right SG8_l1 (by positivity)
  have hbt := bluestein_cert_sound (K := 193) (M := 4096) (shift := 192) (lenOut := 4096) (B := 65) (tol := 680564733841876926926749214863536422912) (cs := 256) (chunks := 16) (p := 4) (by omega) (by omega) rfl (by omega) (by norm_num) (by norm_num) (by norm_num) (fun k _ => cb_lane (by omega) (by norm_num) harp_b k) (fun k _ => cb_lane (by omega) (by norm_num) harm_b k) (fun k _ => cb_lane (by omega) (by norm_num) haip_b k) (fun k _ => cb_lane (by omega) (by norm_num) haim_b k) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrp_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrm_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcip_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcim_b d) (Nat.pow_le_pow_right (by omega) (by omega))) ha_s hL1p (fun d hd => ch4096_sound d (by omega)) (fun r hr => by rw [rotChirp_mod4 4]; exact norm_rotChirp_0 (ch4096_sound r (by omega))) (by positivity) (by positivity) ft_A_8_conv_4
  have hpi := pi_bounds
  have hpow : (2 * π * (192 / 8) * (1 / (2 * 512))) ^ 4 ≤ (2 * (3141593 / 1000000) * (192 / 8) * (1 / (2 * 512))) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith only [hpi.2]) 4
  intro r hr; refine (hbt r hr).trans ?_
  norm_num [Nat.factorial] at hpow ⊢; linarith only [hpow]
private lemma ft_A_8_u_snd_5 : ∀ k < 193, |(laneInt 80 ft_A_8_up_5 ft_A_8_um_5 k : ℝ) / 2 ^ 64 - SG8.cR k * (2 * π * SG8.sR k * (1 / (2 * 512))) ^ 5 / (Nat.factorial 5 : ℝ)| ≤ ((457814613 : ℝ) / 10000000000000000000000000000) := fun k hk => by
  have hap := ft_A_8_a_4; simp only [Bool.and_eq_true] at hap
  have hchk := checkEserStream_of_forall 80 64 5 73786976294838206464 14148475504056881 0 0 0 193 0 0 0 ft_A_8_up_4 ft_A_8_um_4 ft_A_8_up_5 ft_A_8_um_5 (fun r hr => by simpa using checkEserChk_sound 256 80 64 5 73786976294838206464 14148475504056881 0 0 0 1 0 193 0 0 0 _ _ _ _ ft_A_8_u_5 r (by omega) (by omega))
  have hm := mul_idx_scale_sound (by omega : 0 < 5) hchk ft_A_8_alu (u := fun r => SG8.cR r * (2 * π * SG8.sR r * (1 / (2 * 512))) ^ 4 / (Nat.factorial 4 : ℝ)) (δu := ((101078693 : ℝ) / 1250000000000000000000000000)) (Mu := (2 : ℝ) ^ 44 / 2 ^ 64 + ((101078693 : ℝ) / 1250000000000000000000000000)) ft_A_8_u_snd_4 (fun r hr => abs_exact_le_of_cb (by omega) (by norm_num) hap.1.1.1.1.1.1.1.1.1 hap.1.1.1.1.1.1.1.1.2 (ft_A_8_u_snd_4 r hr)) (by positivity) (by positivity) k hk
  rw [show SG8.cR k * (2 * π * SG8.sR k * (1 / (2 * 512))) ^ 5 / (Nat.factorial 5 : ℝ) = ((0 + (k : ℤ) : ℤ) : ℝ) * (2 * π * (1 / (2 * 512)) / 8) * (SG8.cR k * (2 * π * SG8.sR k * (1 / (2 * 512))) ^ 4 / (Nat.factorial 4 : ℝ)) / (5 : ℕ) by simp only [SG8, SGroup.sR, Nat.zero_add, Nat.factorial_succ, pow_succ]; push_cast; ring]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
  have hkR : (k : ℝ) ≤ 192 := by exact_mod_cast (by omega : k ≤ 192)
  norm_num; linarith only [hkR]
private lemma ft_A_8_T_5 : ∀ r < 4096, |(laneInt 80 ft_A_8_Tp_5 ft_A_8_Tm_5 r : ℝ) / 2 ^ 64 - (∑ k ∈ range 193, I ^ 5 * Complex.ofReal (SG8.cR k * (2 * π * SG8.sR k * (1 / (2 * 512))) ^ 5 / (Nat.factorial 5 : ℝ)) * Complex.exp (2 * π * I * (k : ℂ) * (r : ℂ) / ((4096 : ℕ) : ℂ))).re| ≤ ((132610717 : ℝ) / 20000000000000000000000) := by
  have hch_bd := ch4096_bd; simp only [Bool.and_eq_true] at hch_bd
  rcases hch_bd with ⟨⟨⟨hcrp_b, hcrm_b⟩, hcip_b⟩, hcim_b⟩
  have ha_c := ft_A_8_a_5; simp only [Bool.and_eq_true] at ha_c
  rcases ha_c with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hup_b, hum_b⟩, harp_b⟩, harm_b⟩, haip_b⟩, haim_b⟩, _⟩, _⟩, hmr⟩, hmi⟩
  have hmrw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 193 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 1 0 193 _ _ _ _ _ _ hmr k (by omega) (by omega))
  have hmiw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 193 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 1 0 193 _ _ _ _ _ _ hmi k (by omega) (by omega))
  have ha_s := mul_real_chirp_sound hmrw hmiw ft_A_8_u_snd_5 (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hup_b hum_b (ft_A_8_u_snd_5 k hk)) (fun k hk => ch4096_sound k (by omega)) (fun k _ => by rw [show π * I * ((k : ℂ) ^ 2) / 4096 = (((π * ((k : ℝ) ^ 2) / 4096 : ℝ) : ℂ)) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]) (by positivity) (by positivity)
  have hL1p : ∑ k ∈ range 193, |SG8.cR k * (2 * π * SG8.sR k * (1 / (2 * 512))) ^ 5 / (Nat.factorial 5 : ℝ)| ≤ ((12269035980733486 : ℝ) / 2 ^ 48) * (2 * π * (192 / 8) * (1 / (2 * 512))) ^ 5 / (Nat.factorial 5 : ℝ) := by
    calc _ ≤ ∑ k ∈ range 193, |SG8.cR k| * ((2 * π * (192 / 8) * (1 / (2 * 512))) ^ 5 / (Nat.factorial 5 : ℝ)) := Finset.sum_le_sum fun k hk => by
          have hsr0 : 0 ≤ SG8.sR k := by unfold SGroup.sR; positivity
          rw [abs_div, abs_mul, abs_pow, abs_of_nonneg (a := 2 * π * SG8.sR k * (1 / (2 * 512))) (by positivity), abs_of_pos (a := (Nat.factorial 5 : ℝ)) (Nat.cast_pos.mpr (Nat.factorial_pos 5)), mul_div_assoc]
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 5) (by positivity)) (abs_nonneg _)
          have hsk : SG8.sR k ≤ (192 : ℝ) / 8 := by simp only [SG8, SGroup.sR, Nat.zero_add]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by have := Finset.mem_range.mp hk; omega : k ≤ 192)) (by positivity)
          have : 0 ≤ π := pi_pos.le; nlinarith only [hsk, this]
      _ = (∑ k ∈ range 193, |SG8.cR k|) * _ := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right SG8_l1 (by positivity)
  have hbt := bluestein_cert_sound (K := 193) (M := 4096) (shift := 192) (lenOut := 4096) (B := 65) (tol := 680564733841876926926749214863536422912) (cs := 256) (chunks := 16) (p := 5) (by omega) (by omega) rfl (by omega) (by norm_num) (by norm_num) (by norm_num) (fun k _ => cb_lane (by omega) (by norm_num) harp_b k) (fun k _ => cb_lane (by omega) (by norm_num) harm_b k) (fun k _ => cb_lane (by omega) (by norm_num) haip_b k) (fun k _ => cb_lane (by omega) (by norm_num) haim_b k) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrp_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrm_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcip_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcim_b d) (Nat.pow_le_pow_right (by omega) (by omega))) ha_s hL1p (fun d hd => ch4096_sound d (by omega)) (fun r hr => by rw [rotChirp_mod4 5]; exact norm_rotChirp_1 (ch4096_sound r (by omega))) (by positivity) (by positivity) ft_A_8_conv_5
  have hpi := pi_bounds
  have hpow : (2 * π * (192 / 8) * (1 / (2 * 512))) ^ 5 ≤ (2 * (3141593 / 1000000) * (192 / 8) * (1 / (2 * 512))) ^ 5 := pow_le_pow_left₀ (by positivity) (by linarith only [hpi.2]) 5
  intro r hr; refine (hbt r hr).trans ?_
  norm_num [Nat.factorial] at hpow ⊢; linarith only [hpow]
private lemma ft_A_8_u_snd_6 : ∀ k < 193, |(laneInt 80 ft_A_8_up_6 ft_A_8_um_6 k : ℝ) / 2 ^ 64 - SG8.cR k * (2 * π * SG8.sR k * (1 / (2 * 512))) ^ 6 / (Nat.factorial 6 : ℝ)| ≤ ((186320661 : ℝ) / 5000000000000000000000000000) := fun k hk => by
  have hap := ft_A_8_a_5; simp only [Bool.and_eq_true] at hap
  have hchk := checkEserStream_of_forall 80 64 6 73786976294838206464 14148475504056881 0 0 0 193 0 0 0 ft_A_8_up_5 ft_A_8_um_5 ft_A_8_up_6 ft_A_8_um_6 (fun r hr => by simpa using checkEserChk_sound 256 80 64 6 73786976294838206464 14148475504056881 0 0 0 1 0 193 0 0 0 _ _ _ _ ft_A_8_u_6 r (by omega) (by omega))
  have hm := mul_idx_scale_sound (by omega : 0 < 6) hchk ft_A_8_alu (u := fun r => SG8.cR r * (2 * π * SG8.sR r * (1 / (2 * 512))) ^ 5 / (Nat.factorial 5 : ℝ)) (δu := ((457814613 : ℝ) / 10000000000000000000000000000)) (Mu := (2 : ℝ) ^ 38 / 2 ^ 64 + ((457814613 : ℝ) / 10000000000000000000000000000)) ft_A_8_u_snd_5 (fun r hr => abs_exact_le_of_cb (by omega) (by norm_num) hap.1.1.1.1.1.1.1.1.1 hap.1.1.1.1.1.1.1.1.2 (ft_A_8_u_snd_5 r hr)) (by positivity) (by positivity) k hk
  rw [show SG8.cR k * (2 * π * SG8.sR k * (1 / (2 * 512))) ^ 6 / (Nat.factorial 6 : ℝ) = ((0 + (k : ℤ) : ℤ) : ℝ) * (2 * π * (1 / (2 * 512)) / 8) * (SG8.cR k * (2 * π * SG8.sR k * (1 / (2 * 512))) ^ 5 / (Nat.factorial 5 : ℝ)) / (6 : ℕ) by simp only [SG8, SGroup.sR, Nat.zero_add, Nat.factorial_succ, pow_succ]; push_cast; ring]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
  have hkR : (k : ℝ) ≤ 192 := by exact_mod_cast (by omega : k ≤ 192)
  norm_num; linarith only [hkR]
private lemma ft_A_8_T_6 : ∀ r < 4096, |(laneInt 80 ft_A_8_Tp_6 ft_A_8_Tm_6 r : ℝ) / 2 ^ 64 - (∑ k ∈ range 193, I ^ 6 * Complex.ofReal (SG8.cR k * (2 * π * SG8.sR k * (1 / (2 * 512))) ^ 6 / (Nat.factorial 6 : ℝ)) * Complex.exp (2 * π * I * (k : ℂ) * (r : ℂ) / ((4096 : ℕ) : ℂ))).re| ≤ ((51867191 : ℝ) / 250000000000000000000000) := by
  have hch_bd := ch4096_bd; simp only [Bool.and_eq_true] at hch_bd
  rcases hch_bd with ⟨⟨⟨hcrp_b, hcrm_b⟩, hcip_b⟩, hcim_b⟩
  have ha_c := ft_A_8_a_6; simp only [Bool.and_eq_true] at ha_c
  rcases ha_c with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hup_b, hum_b⟩, harp_b⟩, harm_b⟩, haip_b⟩, haim_b⟩, _⟩, _⟩, hmr⟩, hmi⟩
  have hmrw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 193 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 1 0 193 _ _ _ _ _ _ hmr k (by omega) (by omega))
  have hmiw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 193 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 1 0 193 _ _ _ _ _ _ hmi k (by omega) (by omega))
  have ha_s := mul_real_chirp_sound hmrw hmiw ft_A_8_u_snd_6 (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hup_b hum_b (ft_A_8_u_snd_6 k hk)) (fun k hk => ch4096_sound k (by omega)) (fun k _ => by rw [show π * I * ((k : ℂ) ^ 2) / 4096 = (((π * ((k : ℝ) ^ 2) / 4096 : ℝ) : ℂ)) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]) (by positivity) (by positivity)
  have hL1p : ∑ k ∈ range 193, |SG8.cR k * (2 * π * SG8.sR k * (1 / (2 * 512))) ^ 6 / (Nat.factorial 6 : ℝ)| ≤ ((12269035980733486 : ℝ) / 2 ^ 48) * (2 * π * (192 / 8) * (1 / (2 * 512))) ^ 6 / (Nat.factorial 6 : ℝ) := by
    calc _ ≤ ∑ k ∈ range 193, |SG8.cR k| * ((2 * π * (192 / 8) * (1 / (2 * 512))) ^ 6 / (Nat.factorial 6 : ℝ)) := Finset.sum_le_sum fun k hk => by
          have hsr0 : 0 ≤ SG8.sR k := by unfold SGroup.sR; positivity
          rw [abs_div, abs_mul, abs_pow, abs_of_nonneg (a := 2 * π * SG8.sR k * (1 / (2 * 512))) (by positivity), abs_of_pos (a := (Nat.factorial 6 : ℝ)) (Nat.cast_pos.mpr (Nat.factorial_pos 6)), mul_div_assoc]
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 6) (by positivity)) (abs_nonneg _)
          have hsk : SG8.sR k ≤ (192 : ℝ) / 8 := by simp only [SG8, SGroup.sR, Nat.zero_add]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by have := Finset.mem_range.mp hk; omega : k ≤ 192)) (by positivity)
          have : 0 ≤ π := pi_pos.le; nlinarith only [hsk, this]
      _ = (∑ k ∈ range 193, |SG8.cR k|) * _ := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right SG8_l1 (by positivity)
  have hbt := bluestein_cert_sound (K := 193) (M := 4096) (shift := 192) (lenOut := 4096) (B := 65) (tol := 680564733841876926926749214863536422912) (cs := 256) (chunks := 16) (p := 6) (by omega) (by omega) rfl (by omega) (by norm_num) (by norm_num) (by norm_num) (fun k _ => cb_lane (by omega) (by norm_num) harp_b k) (fun k _ => cb_lane (by omega) (by norm_num) harm_b k) (fun k _ => cb_lane (by omega) (by norm_num) haip_b k) (fun k _ => cb_lane (by omega) (by norm_num) haim_b k) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrp_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrm_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcip_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcim_b d) (Nat.pow_le_pow_right (by omega) (by omega))) ha_s hL1p (fun d hd => ch4096_sound d (by omega)) (fun r hr => by rw [rotChirp_mod4 6]; exact norm_rotChirp_2 (ch4096_sound r (by omega))) (by positivity) (by positivity) ft_A_8_conv_6
  have hpi := pi_bounds
  have hpow : (2 * π * (192 / 8) * (1 / (2 * 512))) ^ 6 ≤ (2 * (3141593 / 1000000) * (192 / 8) * (1 / (2 * 512))) ^ 6 := pow_le_pow_left₀ (by positivity) (by linarith only [hpi.2]) 6
  intro r hr; refine (hbt r hr).trans ?_
  norm_num [Nat.factorial] at hpow ⊢; linarith only [hpow]
theorem ft_A_8_sound {j : ℕ} (hj1 : 282 ≤ j) (hj2 : j < 8192) {u : ℝ} (hu : |u| ≤ 1) :
    |SG8.fourier ((j : ℝ) / 512 + u / (2 * 512)) -
      ∑ i ∈ range (14 + 1), (∑ q ∈ range (i + 1),
        (if q < 4 then (laneInt 80 (ev_A_8_EpFn q) (ev_A_8_EmFn q) (j - 282) : ℝ) / 2 ^ 64 else 0) *
        (if i - q < 7 then (laneInt 80 (ft_A_8_TpFn (i - q)) (ft_A_8_TmFn (i - q)) (j % 4096) : ℝ) / 2 ^ 64 else 0)) * u ^ i| ≤ ((190600681 : ℝ) / 12500000000000000) := by
  have hpi := pi_bounds; have ha0 : 0 < SG8.aR := by norm_num [SG8, SGroup.aR]
  have henv := env_taylor_sound (a := SG8.aR) (η := 1 / (2 * 512)) (A := ((76703 : ℝ) / 50000000)) (B := ((234091 : ℝ) / 5000000000000)) (ylo := ((563 : ℝ) / 1024)) (y0 := (j : ℝ) / 512) (mE := 3) (Ep := ev_A_8_EpFn) (Em := ev_A_8_EmFn) (δE := fun q => match q with | 0 => ((576500667 : ℝ) / 10000000000000000000) | 1 => ((22549887 : ℝ) / 250000000000000000000) | 2 => ((144503961 : ℝ) / 2000000000000000000000000) | 3 => ((470089739 : ℝ) / 5000000000000000000000000000) | _ => 0) ha0 (by positivity) (by norm_num) (by (have hjR : (282 : ℝ) ≤ j := by exact_mod_cast hj1); linarith only [hjR]) (fun x hx => by (have hjR : (j : ℝ) ≤ 8191 := by exact_mod_cast (by omega : j ≤ 8191)); (have hx0 : 0 ≤ x := by (have hj0R : (282 : ℝ) ≤ j := by exact_mod_cast hj1); linarith only [hx.1, hj0R]); (have hxb : x ≤ (8191 : ℝ) / 512 + 1 / (2 * 512) := by linarith only [hx.2, hjR]); rw [abs_of_nonneg (by positivity)]; simp only [SG8, SGroup.aR]; push_cast; nlinarith only [hxb, hx0, hpi.2, pi_pos]) (by simp only [SG8, SGroup.aR]; push_cast; linarith only [hpi.2]) (j - 282) (fun q hq => by match q with | 0 => rw [env_eq_base SG8.aR 512 282 (j - 282) j 0 (by omega)]; exact ev_A_8_E_0 (j - 282) (by omega) | 1 => rw [env_eq_base SG8.aR 512 282 (j - 282) j 1 (by omega)]; exact ev_A_8_E_1 (j - 282) (by omega) | 2 => rw [env_eq_base SG8.aR 512 282 (j - 282) j 2 (by omega)]; exact ev_A_8_E_2 (j - 282) (by omega) | 3 => rw [env_eq_base SG8.aR 512 282 (j - 282) j 3 (by omega)]; exact ev_A_8_E_3 (j - 282) (by omega) | _ + 4 => omega) hu
  have hecE : ecoef ((76703 : ℝ) / 50000000) ((234091 : ℝ) / 5000000000000) (3 + 1) ≤ ((28694429 : ℝ) / 100000000000000000000) := by simpa using ecoef_le_of_rat ((76703 : ℚ) / 50000000) ((234091 : ℚ) / 5000000000000) ((28694429 : ℚ) / 100000000000000000000) (3 + 1) (by decide +kernel)
  have hey : Real.exp (-π * (((563 : ℝ) / 1024)) ^ 2 / SG8.aR) ≤ ((7961 : ℝ) / 8000) := by
    have h := exp_pi_le (by omega : 0 < 67108864) (by positivity : 0 < 8000) c_ev_A_8_eylo; push_cast at h
    rw [show -π * (((563 : ℝ) / 1024)) ^ 2 / SG8.aR = π * ((((-316969) : ℝ) / 67108864)) by simp [SG8, SGroup.aR]; ring]; exact h
  have htrig := group_fourier_taylor (G := SG8) (Q := 512) (M := 4096) (mT := 6) (η := 1 / (2 * 512)) (smax := 192 / 8) (Tp := ft_A_8_TpFn) (Tm := ft_A_8_TmFn) (δT := fun p => match p with | 0 => ((69319313 : ℝ) / 2000000000000000) | 1 => ((308036321 : ℝ) / 100000000000000000) | 2 => ((10223133 : ℝ) / 62500000000000000) | 3 => ((2879007 : ℝ) / 400000000000000000) | 4 => ((234149669 : ℝ) / 1000000000000000000000) | 5 => ((132610717 : ℝ) / 20000000000000000000000) | 6 => ((51867191 : ℝ) / 250000000000000000000000) | _ => 0) rfl (by omega) (by norm_num [SG8]) (by norm_num [SG8]) (by positivity) (by norm_num) SG8_l1 (fun k hk => by simp only [SG8, SGroup.sR, Nat.zero_add]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by (dsimp [SG8] at hk); omega : k ≤ 192)) (by positivity)) j (fun p hp => by (have hmod : j % 4096 < 4096 := by exact Nat.mod_lt j (by omega)); match p with | 0 => exact ft_A_8_T_0 (j % 4096) hmod | 1 => exact ft_A_8_T_1 (j % 4096) hmod | 2 => exact ft_A_8_T_2 (j % 4096) hmod | 3 => exact ft_A_8_T_3 (j % 4096) hmod | 4 => exact ft_A_8_T_4 (j % 4096) hmod | 5 => exact ft_A_8_T_5 (j % 4096) hmod | 6 => exact ft_A_8_T_6 (j % 4096) hmod | _ + 7 => omega) hu
  have hfg := fourier_group_prod_err (G := SG8) (m := 14) (mE := 3) (mT := 6) (Q := 512) (M := 4096) (j := j) (t := j - 282) (η := 1 / (2 * 512)) (Emax := ∑ q ∈ range (3 + 1), (fun q => match q with | 0 => (2 : ℝ) ^ 62 / 2 ^ 64 | 1 => (2 : ℝ) ^ 50 / 2 ^ 64 | 2 => (2 : ℝ) ^ 38 / 2 ^ 64 | 3 => (2 : ℝ) ^ 25 / 2 ^ 64 | _ => 0) q) (Ebd := fun q => match q with | 0 => (2 : ℝ) ^ 62 / 2 ^ 64 | 1 => (2 : ℝ) ^ 50 / 2 ^ 64 | 2 => (2 : ℝ) ^ 38 / 2 ^ 64 | 3 => (2 : ℝ) ^ 25 / 2 ^ 64 | _ => 0) (Tbd := fun r => match r with | 0 => (2 : ℝ) ^ 68 / 2 ^ 64 | 1 => (2 : ℝ) ^ 64 / 2 ^ 64 | 2 => (2 : ℝ) ^ 58 / 2 ^ 64 | 3 => (2 : ℝ) ^ 53 / 2 ^ 64 | 4 => (2 : ℝ) ^ 47 / 2 ^ 64 | 5 => (2 : ℝ) ^ 41 / 2 ^ 64 | 6 => (2 : ℝ) ^ 35 / 2 ^ 64 | _ => 0) hu ((abs_nonneg _).trans henv) ((abs_nonneg _).trans htrig) (by simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]; norm_num) SG8_l1 henv htrig (fun q hq => by match q with | 0 => have hb := ev_A_8_bd_0; simp only [Bool.and_eq_true] at hb; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]; exact div_le_div_of_nonneg_right (cb_laneInt_abs (by omega) (by norm_num) hb.1 hb.2 _) (by positivity) | 1 => have hb := ev_A_8_bd_1; simp only [Bool.and_eq_true] at hb; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]; exact div_le_div_of_nonneg_right (cb_laneInt_abs (by omega) (by norm_num) hb.1 hb.2 _) (by positivity) | 2 => have hb := ev_A_8_bd_2; simp only [Bool.and_eq_true] at hb; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]; exact div_le_div_of_nonneg_right (cb_laneInt_abs (by omega) (by norm_num) hb.1 hb.2 _) (by positivity) | 3 => have hb := ev_A_8_bd_3; simp only [Bool.and_eq_true] at hb; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]; exact div_le_div_of_nonneg_right (cb_laneInt_abs (by omega) (by norm_num) hb.1 hb.2 _) (by positivity) | _ + 4 => omega) (fun r hr => by match r with | 0 => have hb := ft_A_8_a_0; simp only [Bool.and_eq_true] at hb; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]; exact div_le_div_of_nonneg_right (cb_laneInt_abs (by omega) (by norm_num) hb.1.1.1.2 hb.1.1.2 _) (by positivity) | 1 => have hb := ft_A_8_a_1; simp only [Bool.and_eq_true] at hb; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]; exact div_le_div_of_nonneg_right (cb_laneInt_abs (by omega) (by norm_num) hb.1.1.1.2 hb.1.1.2 _) (by positivity) | 2 => have hb := ft_A_8_a_2; simp only [Bool.and_eq_true] at hb; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]; exact div_le_div_of_nonneg_right (cb_laneInt_abs (by omega) (by norm_num) hb.1.1.1.2 hb.1.1.2 _) (by positivity) | 3 => have hb := ft_A_8_a_3; simp only [Bool.and_eq_true] at hb; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]; exact div_le_div_of_nonneg_right (cb_laneInt_abs (by omega) (by norm_num) hb.1.1.1.2 hb.1.1.2 _) (by positivity) | 4 => have hb := ft_A_8_a_4; simp only [Bool.and_eq_true] at hb; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]; exact div_le_div_of_nonneg_right (cb_laneInt_abs (by omega) (by norm_num) hb.1.1.1.2 hb.1.1.2 _) (by positivity) | 5 => have hb := ft_A_8_a_5; simp only [Bool.and_eq_true] at hb; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]; exact div_le_div_of_nonneg_right (cb_laneInt_abs (by omega) (by norm_num) hb.1.1.1.2 hb.1.1.2 _) (by positivity) | 6 => have hb := ft_A_8_a_6; simp only [Bool.and_eq_true] at hb; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]; exact div_le_div_of_nonneg_right (cb_laneInt_abs (by omega) (by norm_num) hb.1.1.1.2 hb.1.1.2 _) (by positivity) | _ + 7 => omega) le_rfl
  rw [show u / (2 * (512 : ℝ)) = 1 / (2 * 512) * u by ring]
  refine hfg.trans ?_
  have hpowT : (2 * π * (192 / 8) * (1 / (2 * 512))) ^ (6 + 1) ≤ (2 * (3141593 / 1000000) * (192 / 8) * (1 / (2 * 512))) ^ (6 + 1) := pow_le_pow_left₀ (by positivity) (by linarith only [hpi.2]) (6 + 1)
  have hsq_le : 2 / Real.sqrt SG8.aR ≤ (4611686018427387904 + 1 : ℝ) / 2 ^ 64 := by linarith only [(abs_le.mp isq_8_near).1]
  have hprod1 : 2 / Real.sqrt SG8.aR * Real.exp (-π * (((563 : ℝ) / 1024)) ^ 2 / SG8.aR) ≤ ((4611686018427387904 + 1 : ℝ) / 2 ^ 64) * ((7961 : ℝ) / 8000) := mul_le_mul hsq_le hey (Real.exp_nonneg _) (by positivity)
  have hprod2 : 2 / Real.sqrt SG8.aR * Real.exp (-π * (((563 : ℝ) / 1024)) ^ 2 / SG8.aR) * ecoef ((76703 : ℝ) / 50000000) ((234091 : ℝ) / 5000000000000) (3 + 1) ≤ ((4611686018427387904 + 1 : ℝ) / 2 ^ 64) * ((7961 : ℝ) / 8000) * ((28694429 : ℝ) / 100000000000000000000) := mul_le_mul hprod1 hecE (ecoef_nonneg (by norm_num) (by norm_num) (3 + 1)) (by positivity)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [Nat.factorial] at hpowT hprod2 ⊢; linarith only [hpowT, hprod2]

noncomputable def ev_A_9_EpFn : ℕ → ℕ | 0 => ev_A_9_Ep_0 | 1 => ev_A_9_Ep_1 | 2 => ev_A_9_Ep_2 | 3 => ev_A_9_Ep_3 | _ => 0
noncomputable def ev_A_9_EmFn : ℕ → ℕ | 0 => ev_A_9_Em_0 | 1 => ev_A_9_Em_1 | 2 => ev_A_9_Em_2 | 3 => ev_A_9_Em_3 | _ => 0
noncomputable def ft_A_9_TpFn : ℕ → ℕ | 0 => ft_A_9_Tp_0 | 1 => ft_A_9_Tp_1 | 2 => ft_A_9_Tp_2 | 3 => ft_A_9_Tp_3 | 4 => ft_A_9_Tp_4 | 5 => ft_A_9_Tp_5 | _ => 0
noncomputable def ft_A_9_TmFn : ℕ → ℕ | 0 => ft_A_9_Tm_0 | 1 => ft_A_9_Tm_1 | 2 => ft_A_9_Tm_2 | 3 => ft_A_9_Tm_3 | 4 => ft_A_9_Tm_4 | 5 => ft_A_9_Tm_5 | _ => 0
private lemma ev_A_9_E_0 : ∀ k < 7910, |(laneInt 80 ev_A_9_Ep_0 ev_A_9_Em_0 k : ℝ) / 2 ^ 64 - 2 / Real.sqrt SG9.aR * Real.exp (-π * (1 / SG9.aR) * (((282 + k : ℤ) : ℝ) / 512) ^ 2) * ecoef ((((282 + k : ℤ) : ℝ)) * (-2 * π * (1 / SG9.aR) * (1 / (2 * 512)) / 512)) (-π * (1 / SG9.aR) * (1 / (2 * 512)) ^ 2) 0| ≤ ((203823767 : ℝ) / 5000000000000000000) := by
  have hrec := ev_A_9_rec; simp only [Bool.and_eq_true, beq_iff_eq] at hrec
  rcases hrec with ⟨⟨⟨⟨he0e, hd0e⟩, hdchk⟩, hechk⟩, hscchk⟩
  have he0 := exp_pi_near (by omega : 0 < 8388608) c_ev_A_9_e0
  have hd0 := exp_pi_near (by omega : 0 < 33554432) c_ev_A_9_d0
  have hw := exp_pi_near (by omega : 0 < 16777216) c_ev_A_9_w
  have hdw := checkScaleConstW_of_forall 80 80 18446740619492222666 0 64 36893488147419103232 7909 _ 0 _ 0 (fun k hk => by simpa using checkScaleConstChk_sound 256 80 80 18446740619492222666 0 64 36893488147419103232 31 0 7909 _ 0 _ 0 hdchk k (by omega) (by omega))
  have hew := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 7909 _ 0 _ 0 _ 0 (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 31 0 7909 _ 0 _ 0 _ 0 hechk k (by omega) (by omega))
  have hsc := checkScaleConstW_of_forall 80 80 3260954456333195553 0 64 36893488147419103232 7910 _ 0 _ 0 (fun k hk => by simpa using checkScaleConstChk_sound 256 80 80 3260954456333195553 0 64 36893488147419103232 31 0 7910 _ 0 _ 0 hscchk k (by omega) (by omega))
  have her := exp_rec_cert_sound (W := 80) (P := 64) (N := 7909) (tol := 36893488147419103232) (c := 1 / SG9.aR) (y0 := 282 / 512) (Δ := 1 / 512) (e0 := 16 / 2 ^ 64) (ew := 16 / 2 ^ 64) (by norm_num [SG9, SGroup.aR]) (by norm_num) (by norm_num) (by positivity) (by positivity) (by rw [he0e]; convert he0 using 3; simp [SG9, SGroup.aR]; ring) (by rw [hd0e]; convert hd0 using 3; simp [SG9, SGroup.aR]; ring) (by convert hw using 3; simp [SG9, SGroup.aR]; ring) hdw hew (by norm_num) (by norm_num)
  have hisq := isq_9_near
  have ha0 : 0 < SG9.aR := by norm_num [SG9, SGroup.aR]
  have hMc : |2 / Real.sqrt SG9.aR| ≤ (3260954456333195553 + 1 : ℝ) / 2 ^ 64 := by rw [abs_of_pos (by positivity)]; linarith only [(abs_le.mp hisq).1]
  have hss := scale_const_stream_sound hsc (by simpa using hisq) hMc (x := fun k => Real.exp (-π * (1 / SG9.aR) * ((282 : ℝ) / 512 + k * (1 / 512)) ^ 2)) (δx := 16 / 2 ^ 64 + (7909 : ℝ) * (2 * (16 / 2 ^ 64 + (7909 : ℝ) * (2 * (16 / 2 ^ 64) + (36893488147419103232 : ℝ) / 2 ^ 128)) + (36893488147419103232 : ℝ) / 2 ^ 128)) (fun k hk => by have h := her k (by omega); simp only [laneInt, lane_zero, Nat.cast_zero, sub_zero] at h ⊢; exact h.trans (by (have hkR : (k : ℝ) ≤ 7909 := by exact_mod_cast (by omega : k ≤ 7909)); push_cast; linarith only [hkR])) (by positivity) (by positivity)
  intro k hk; have hs := hss k hk; simp only [ev_A_9_Em_0, laneInt, lane_zero, Nat.cast_zero, sub_zero] at hs ⊢
  have hex1 : |Real.exp (-π * (1 / SG9.aR) * ((282 : ℝ) / 512 + k * (1 / 512)) ^ 2)| ≤ 1 := by rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.mpr (by rw [show -π * (1 / SG9.aR) * ((282 : ℝ) / 512 + k * (1 / 512)) ^ 2 = -(π * (1 / SG9.aR) * ((282 : ℝ) / 512 + k * (1 / 512)) ^ 2) by ring]; exact neg_nonpos.mpr (by positivity))
  simp only [ecoef_zero, mul_one, Int.cast_add, Int.cast_natCast, Int.cast_ofNat, show ((282 : ℝ) + k) / 512 = (282 : ℝ) / 512 + k * (1 / 512) by ring]
  exact hs.trans (by push_cast; linarith only [hex1])
private lemma ev_A_9_al : |(((0 : ℤ) - 1727108826179 : ℤ) : ℝ) / 2 ^ 64 - (-2 * π * (1 / SG9.aR) * (1 / (2 * 512)) / 512)| ≤ 16 / 2 ^ 64 := by have h := pi_mul_near (by omega : 0 < 33554432) c_ev_A_9_al; convert h using 2; simp [SG9, SGroup.aR]; ring
private lemma ev_A_9_tb : |(((0 : ℤ) - 863554413089 : ℤ) : ℝ) / 2 ^ 64 - 2 * (-π * (1 / SG9.aR) * (1 / (2 * 512)) ^ 2)| ≤ 16 / 2 ^ 64 := by have h := pi_mul_near (by omega : 0 < 67108864) c_ev_A_9_tb; convert h using 2; simp [SG9, SGroup.aR]; ring
private lemma ev_A_9_E_1 : ∀ k < 7910, |(laneInt 80 ev_A_9_Ep_1 ev_A_9_Em_1 k : ℝ) / 2 ^ 64 - 2 / Real.sqrt SG9.aR * Real.exp (-π * (1 / SG9.aR) * (((282 + k : ℤ) : ℝ) / 512) ^ 2) * ecoef ((((282 + k : ℤ) : ℝ)) * (-2 * π * (1 / SG9.aR) * (1 / (2 * 512)) / 512)) (-π * (1 / SG9.aR) * (1 / (2 * 512)) ^ 2) 1| ≤ ((330386061 : ℝ) / 10000000000000000000000) := fun k hk => by
  have hb0 := ev_A_9_bd_0; simp only [Bool.and_eq_true] at hb0
  have hchk := checkEserStream_of_forall 80 64 1 36893488147419103232 0 1727108826179 0 0 7910 282 0 0 ev_A_9_Ep_0 0 ev_A_9_Ep_1 ev_A_9_Em_1 (fun r hr => by simpa using checkEserChk_sound 256 80 64 1 36893488147419103232 0 1727108826179 0 0 31 0 7910 282 0 0 _ _ _ _ ev_A_9_eser_1 r (by omega) (by omega))
  have hm := mul_idx_scale_sound (by omega : 0 < 1) hchk ev_A_9_al (u := fun r => 2 / Real.sqrt SG9.aR * Real.exp (-π * (1 / SG9.aR) * (((282 + r : ℤ) : ℝ) / 512) ^ 2)) (δu := ((203823767 : ℝ) / 5000000000000000000)) (Mu := (2 : ℝ) ^ 62 / 2 ^ 64 + ((203823767 : ℝ) / 5000000000000000000)) (fun r hr => by simpa [ev_A_9_Em_0, ecoef_zero] using ev_A_9_E_0 r hr) (fun r hr => abs_exact_le_of_cb (by omega) (by norm_num) hb0.1 hb0.2 (by simpa [ecoef_zero] using ev_A_9_E_0 r hr)) (by positivity) (by positivity) k hk
  rw [show 2 / Real.sqrt SG9.aR * Real.exp (-π * (1 / SG9.aR) * (((282 + k : ℤ) : ℝ) / 512) ^ 2) * ecoef ((((282 + k : ℤ) : ℝ)) * (-2 * π * (1 / SG9.aR) * (1 / (2 * 512)) / 512)) (-π * (1 / SG9.aR) * (1 / (2 * 512)) ^ 2) 1 = (((282 + k : ℤ) : ℝ)) * (-2 * π * (1 / SG9.aR) * (1 / (2 * 512)) / 512) * (2 / Real.sqrt SG9.aR * Real.exp (-π * (1 / SG9.aR) * (((282 + k : ℤ) : ℝ) / 512) ^ 2)) / (1 : ℕ) by simp [ecoef]; ring]
  refine hm.trans ?_
  have hkR : (k : ℝ) ≤ 7909 := by exact_mod_cast (by omega : k ≤ 7909)
  simp only [Int.cast_add, Int.cast_ofNat, Int.cast_natCast, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (282 : ℝ) + k)]
  norm_num; linarith only [hkR]
private lemma ev_A_9_E_2 : ∀ k < 7910, |(laneInt 80 ev_A_9_Ep_2 ev_A_9_Em_2 k : ℝ) / 2 ^ 64 - 2 / Real.sqrt SG9.aR * Real.exp (-π * (1 / SG9.aR) * (((282 + k : ℤ) : ℝ) / 512) ^ 2) * ecoef ((((282 + k : ℤ) : ℝ)) * (-2 * π * (1 / SG9.aR) * (1 / (2 * 512)) / 512)) (-π * (1 / SG9.aR) * (1 / (2 * 512)) ^ 2) 2| ≤ ((69469027 : ℝ) / 5000000000000000000000000) := fun k hk => by
  have hb0 := ev_A_9_bd_0; have hb1 := ev_A_9_bd_1; simp only [Bool.and_eq_true] at hb0 hb1
  have hchk := checkEserStream_of_forall 80 64 2 36893488147419103232 0 1727108826179 0 863554413089 7910 282 ev_A_9_Ep_0 ev_A_9_Em_0 ev_A_9_Ep_1 ev_A_9_Em_1 ev_A_9_Ep_2 ev_A_9_Em_2 (fun r hr => by simpa using checkEserChk_sound 256 80 64 2 36893488147419103232 0 1727108826179 0 863554413089 31 0 7910 282 _ _ _ _ _ _ ev_A_9_eser_2 r (by omega) (by omega))
  have hm := eser_step_sound (p := 0) hchk ev_A_9_al ev_A_9_tb (base := fun r => 2 / Real.sqrt SG9.aR * Real.exp (-π * (1 / SG9.aR) * (((282 + r : ℤ) : ℝ) / 512) ^ 2)) (δ0 := ((203823767 : ℝ) / 5000000000000000000)) (δ1 := ((330386061 : ℝ) / 10000000000000000000000)) (M0 := (2 : ℝ) ^ 62 / 2 ^ 64 + ((203823767 : ℝ) / 5000000000000000000)) (M1 := (2 : ℝ) ^ 49 / 2 ^ 64 + ((330386061 : ℝ) / 10000000000000000000000)) ev_A_9_E_0 ev_A_9_E_1 (fun r hr => abs_exact_le_of_cb (by omega) (by norm_num) hb0.1 hb0.2 (ev_A_9_E_0 r hr)) (fun r hr => abs_exact_le_of_cb (by omega) (by norm_num) hb1.1 hb1.2 (ev_A_9_E_1 r hr)) (by positivity) (by positivity) (by positivity) (by positivity) k hk
  refine hm.trans ?_
  have hkR : (k : ℝ) ≤ 7909 := by exact_mod_cast (by omega : k ≤ 7909)
  simp only [Int.cast_add, Int.cast_ofNat, Int.cast_natCast, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (282 : ℝ) + k)]
  norm_num; linarith only [hkR]
private lemma ev_A_9_E_3 : ∀ k < 7910, |(laneInt 80 ev_A_9_Ep_3 ev_A_9_Em_3 k : ℝ) / 2 ^ 64 - 2 / Real.sqrt SG9.aR * Real.exp (-π * (1 / SG9.aR) * (((282 + k : ℤ) : ℝ) / 512) ^ 2) * ecoef ((((282 + k : ℤ) : ℝ)) * (-2 * π * (1 / SG9.aR) * (1 / (2 * 512)) / 512)) (-π * (1 / SG9.aR) * (1 / (2 * 512)) ^ 2) 3| ≤ ((583038307 : ℝ) / 10000000000000000000000000000) := fun k hk => by
  have hb0 := ev_A_9_bd_1; have hb1 := ev_A_9_bd_2; simp only [Bool.and_eq_true] at hb0 hb1
  have hchk := checkEserStream_of_forall 80 64 3 55340232221128654848 0 1727108826179 0 863554413089 7910 282 ev_A_9_Ep_1 ev_A_9_Em_1 ev_A_9_Ep_2 ev_A_9_Em_2 ev_A_9_Ep_3 ev_A_9_Em_3 (fun r hr => by simpa using checkEserChk_sound 256 80 64 3 55340232221128654848 0 1727108826179 0 863554413089 31 0 7910 282 _ _ _ _ _ _ ev_A_9_eser_3 r (by omega) (by omega))
  have hm := eser_step_sound (p := 1) hchk ev_A_9_al ev_A_9_tb (base := fun r => 2 / Real.sqrt SG9.aR * Real.exp (-π * (1 / SG9.aR) * (((282 + r : ℤ) : ℝ) / 512) ^ 2)) (δ0 := ((330386061 : ℝ) / 10000000000000000000000)) (δ1 := ((69469027 : ℝ) / 5000000000000000000000000)) (M0 := (2 : ℝ) ^ 49 / 2 ^ 64 + ((330386061 : ℝ) / 10000000000000000000000)) (M1 := (2 : ℝ) ^ 37 / 2 ^ 64 + ((69469027 : ℝ) / 5000000000000000000000000)) ev_A_9_E_1 ev_A_9_E_2 (fun r hr => abs_exact_le_of_cb (by omega) (by norm_num) hb0.1 hb0.2 (ev_A_9_E_1 r hr)) (fun r hr => abs_exact_le_of_cb (by omega) (by norm_num) hb1.1 hb1.2 (ev_A_9_E_2 r hr)) (by positivity) (by positivity) (by positivity) (by positivity) k hk
  refine hm.trans ?_
  have hkR : (k : ℝ) ≤ 7909 := by exact_mod_cast (by omega : k ≤ 7909)
  simp only [Int.cast_add, Int.cast_ofNat, Int.cast_natCast, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (282 : ℝ) + k)]
  norm_num; linarith only [hkR]
private lemma ft_A_9_alu : |(((7074237752028440 : ℤ) - 0 : ℤ) : ℝ) / 2 ^ 64 - (2 * π * (1 / (2 * 512)) / 16)| ≤ 16 / 2 ^ 64 := by have h := pi_mul_near (by omega : 0 < 8192) c_ft_A_9_alu; convert h using 2; ring
private lemma ft_A_9_u_snd_0 : ∀ k < 161, |(laneInt 80 ft_A_9_up_0 ft_A_9_um_0 k : ℝ) / 2 ^ 64 - SG9.cR k * (2 * π * SG9.sR k * (1 / (2 * 512))) ^ 0 / (Nat.factorial 0 : ℝ)| ≤ 0 := fun k _ => by
  simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one, ft_A_9_up_0, ft_A_9_um_0]
  rw [laneInt_shiftLeft_16 (fun r => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) g9_cp_bd r) (Nat.pow_le_pow_right (by omega) (by omega))) (fun r => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) g9_cm_bd r) (Nat.pow_le_pow_right (by omega) (by omega))), SGroup.cR]
  dsimp only [SG9]; rw [sub_self, abs_zero]
private lemma ft_A_9_T_0 : ∀ r < 8192, |(laneInt 80 ft_A_9_Tp_0 ft_A_9_Tm_0 r : ℝ) / 2 ^ 64 - (∑ k ∈ range 161, I ^ 0 * Complex.ofReal (SG9.cR k * (2 * π * SG9.sR k * (1 / (2 * 512))) ^ 0 / (Nat.factorial 0 : ℝ)) * Complex.exp (2 * π * I * (k : ℂ) * (r : ℂ) / ((8192 : ℕ) : ℂ))).re| ≤ ((165700247 : ℝ) / 1000000000000000) := by
  have hch_bd := ch8192_bd; simp only [Bool.and_eq_true] at hch_bd
  rcases hch_bd with ⟨⟨⟨hcrp_b, hcrm_b⟩, hcip_b⟩, hcim_b⟩
  have ha_c := ft_A_9_a_0; simp only [Bool.and_eq_true] at ha_c
  rcases ha_c with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hup_b, hum_b⟩, harp_b⟩, harm_b⟩, haip_b⟩, haim_b⟩, _⟩, _⟩, hmr⟩, hmi⟩
  have hmrw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 161 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 1 0 161 _ _ _ _ _ _ hmr k (by omega) (by omega))
  have hmiw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 161 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 1 0 161 _ _ _ _ _ _ hmi k (by omega) (by omega))
  have ha_s := mul_real_chirp_sound hmrw hmiw ft_A_9_u_snd_0 (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hup_b hum_b (ft_A_9_u_snd_0 k hk)) (fun k hk => ch8192_sound k (by omega)) (fun k _ => by rw [show π * I * ((k : ℂ) ^ 2) / 8192 = (((π * ((k : ℝ) ^ 2) / 8192 : ℝ) : ℂ)) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]) (by positivity) (by positivity)
  have hL1p : ∑ k ∈ range 161, |SG9.cR k * (2 * π * SG9.sR k * (1 / (2 * 512))) ^ 0 / (Nat.factorial 0 : ℝ)| ≤ ((24472340655939479 : ℝ) / 2 ^ 48) * (2 * π * (160 / 16) * (1 / (2 * 512))) ^ 0 / (Nat.factorial 0 : ℝ) := by
    calc _ ≤ ∑ k ∈ range 161, |SG9.cR k| * ((2 * π * (160 / 16) * (1 / (2 * 512))) ^ 0 / (Nat.factorial 0 : ℝ)) := Finset.sum_le_sum fun k hk => by
          have hsr0 : 0 ≤ SG9.sR k := by unfold SGroup.sR; positivity
          rw [abs_div, abs_mul, abs_pow, abs_of_nonneg (a := 2 * π * SG9.sR k * (1 / (2 * 512))) (by positivity), abs_of_pos (a := (Nat.factorial 0 : ℝ)) (Nat.cast_pos.mpr (Nat.factorial_pos 0)), mul_div_assoc]
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 0) (by positivity)) (abs_nonneg _)
          have hsk : SG9.sR k ≤ (160 : ℝ) / 16 := by simp only [SG9, SGroup.sR, Nat.zero_add]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by have := Finset.mem_range.mp hk; omega : k ≤ 160)) (by positivity)
          have : 0 ≤ π := pi_pos.le; nlinarith only [hsk, this]
      _ = (∑ k ∈ range 161, |SG9.cR k|) * _ := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right SG9_l1 (by positivity)
  have hbt := bluestein_cert_sound (K := 161) (M := 8192) (shift := 160) (lenOut := 8192) (B := 65) (tol := 680564733841876926926749214863536422912) (cs := 256) (chunks := 32) (p := 0) (by omega) (by omega) rfl (by omega) (by norm_num) (by norm_num) (by norm_num) (fun k _ => cb_lane (by omega) (by norm_num) harp_b k) (fun k _ => cb_lane (by omega) (by norm_num) harm_b k) (fun k _ => cb_lane (by omega) (by norm_num) haip_b k) (fun k _ => cb_lane (by omega) (by norm_num) haim_b k) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrp_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrm_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcip_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcim_b d) (Nat.pow_le_pow_right (by omega) (by omega))) ha_s hL1p (fun d hd => ch8192_sound d (by omega)) (fun r hr => by rw [rotChirp_mod4 0]; exact norm_rotChirp_0 (ch8192_sound r (by omega))) (by positivity) (by positivity) ft_A_9_conv_0
  intro r hr; refine (hbt r hr).trans ?_; norm_num [Nat.factorial]
private lemma ft_A_9_u_snd_1 : ∀ k < 161, |(laneInt 80 ft_A_9_up_1 ft_A_9_um_1 k : ℝ) / 2 ^ 64 - SG9.cR k * (2 * π * SG9.sR k * (1 / (2 * 512))) ^ 1 / (Nat.factorial 1 : ℝ)| ≤ ((138886299 : ℝ) / 1000000000000000000000000) := fun k hk => by
  have hap := ft_A_9_a_0; simp only [Bool.and_eq_true] at hap
  have hchk := checkEserStream_of_forall 80 64 1 36893488147419103232 7074237752028440 0 0 0 161 0 0 0 ft_A_9_up_0 ft_A_9_um_0 ft_A_9_up_1 ft_A_9_um_1 (fun r hr => by simpa using checkEserChk_sound 256 80 64 1 36893488147419103232 7074237752028440 0 0 0 1 0 161 0 0 0 _ _ _ _ ft_A_9_u_1 r (by omega) (by omega))
  have hm := mul_idx_scale_sound (by omega : 0 < 1) hchk ft_A_9_alu (u := fun r => SG9.cR r * (2 * π * SG9.sR r * (1 / (2 * 512))) ^ 0 / (Nat.factorial 0 : ℝ)) (δu := 0) (Mu := (2 : ℝ) ^ 64 / 2 ^ 64 + 0) ft_A_9_u_snd_0 (fun r hr => abs_exact_le_of_cb (by omega) (by norm_num) hap.1.1.1.1.1.1.1.1.1 hap.1.1.1.1.1.1.1.1.2 (ft_A_9_u_snd_0 r hr)) (by positivity) (by positivity) k hk
  rw [show SG9.cR k * (2 * π * SG9.sR k * (1 / (2 * 512))) ^ 1 / (Nat.factorial 1 : ℝ) = ((0 + (k : ℤ) : ℤ) : ℝ) * (2 * π * (1 / (2 * 512)) / 16) * (SG9.cR k * (2 * π * SG9.sR k * (1 / (2 * 512))) ^ 0 / (Nat.factorial 0 : ℝ)) / (1 : ℕ) by simp only [SG9, SGroup.sR, Nat.zero_add, Nat.factorial_succ, pow_succ]; push_cast; ring]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
  have hkR : (k : ℝ) ≤ 160 := by exact_mod_cast (by omega : k ≤ 160)
  norm_num; linarith only [hkR]
private lemma ft_A_9_T_1 : ∀ r < 8192, |(laneInt 80 ft_A_9_Tp_1 ft_A_9_Tm_1 r : ℝ) / 2 ^ 64 - (∑ k ∈ range 161, I ^ 1 * Complex.ofReal (SG9.cR k * (2 * π * SG9.sR k * (1 / (2 * 512))) ^ 1 / (Nat.factorial 1 : ℝ)) * Complex.exp (2 * π * I * (k : ℂ) * (r : ℂ) / ((8192 : ℕ) : ℂ))).re| ≤ ((102581387 : ℝ) / 10000000000000000) := by
  have hch_bd := ch8192_bd; simp only [Bool.and_eq_true] at hch_bd
  rcases hch_bd with ⟨⟨⟨hcrp_b, hcrm_b⟩, hcip_b⟩, hcim_b⟩
  have ha_c := ft_A_9_a_1; simp only [Bool.and_eq_true] at ha_c
  rcases ha_c with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hup_b, hum_b⟩, harp_b⟩, harm_b⟩, haip_b⟩, haim_b⟩, _⟩, _⟩, hmr⟩, hmi⟩
  have hmrw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 161 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 1 0 161 _ _ _ _ _ _ hmr k (by omega) (by omega))
  have hmiw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 161 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 1 0 161 _ _ _ _ _ _ hmi k (by omega) (by omega))
  have ha_s := mul_real_chirp_sound hmrw hmiw ft_A_9_u_snd_1 (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hup_b hum_b (ft_A_9_u_snd_1 k hk)) (fun k hk => ch8192_sound k (by omega)) (fun k _ => by rw [show π * I * ((k : ℂ) ^ 2) / 8192 = (((π * ((k : ℝ) ^ 2) / 8192 : ℝ) : ℂ)) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]) (by positivity) (by positivity)
  have hL1p : ∑ k ∈ range 161, |SG9.cR k * (2 * π * SG9.sR k * (1 / (2 * 512))) ^ 1 / (Nat.factorial 1 : ℝ)| ≤ ((24472340655939479 : ℝ) / 2 ^ 48) * (2 * π * (160 / 16) * (1 / (2 * 512))) ^ 1 / (Nat.factorial 1 : ℝ) := by
    calc _ ≤ ∑ k ∈ range 161, |SG9.cR k| * ((2 * π * (160 / 16) * (1 / (2 * 512))) ^ 1 / (Nat.factorial 1 : ℝ)) := Finset.sum_le_sum fun k hk => by
          have hsr0 : 0 ≤ SG9.sR k := by unfold SGroup.sR; positivity
          rw [abs_div, abs_mul, abs_pow, abs_of_nonneg (a := 2 * π * SG9.sR k * (1 / (2 * 512))) (by positivity), abs_of_pos (a := (Nat.factorial 1 : ℝ)) (Nat.cast_pos.mpr (Nat.factorial_pos 1)), mul_div_assoc]
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 1) (by positivity)) (abs_nonneg _)
          have hsk : SG9.sR k ≤ (160 : ℝ) / 16 := by simp only [SG9, SGroup.sR, Nat.zero_add]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by have := Finset.mem_range.mp hk; omega : k ≤ 160)) (by positivity)
          have : 0 ≤ π := pi_pos.le; nlinarith only [hsk, this]
      _ = (∑ k ∈ range 161, |SG9.cR k|) * _ := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right SG9_l1 (by positivity)
  have hbt := bluestein_cert_sound (K := 161) (M := 8192) (shift := 160) (lenOut := 8192) (B := 65) (tol := 680564733841876926926749214863536422912) (cs := 256) (chunks := 32) (p := 1) (by omega) (by omega) rfl (by omega) (by norm_num) (by norm_num) (by norm_num) (fun k _ => cb_lane (by omega) (by norm_num) harp_b k) (fun k _ => cb_lane (by omega) (by norm_num) harm_b k) (fun k _ => cb_lane (by omega) (by norm_num) haip_b k) (fun k _ => cb_lane (by omega) (by norm_num) haim_b k) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrp_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrm_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcip_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcim_b d) (Nat.pow_le_pow_right (by omega) (by omega))) ha_s hL1p (fun d hd => ch8192_sound d (by omega)) (fun r hr => by rw [rotChirp_mod4 1]; exact norm_rotChirp_1 (ch8192_sound r (by omega))) (by positivity) (by positivity) ft_A_9_conv_1
  have hpi := pi_bounds
  have hpow : (2 * π * (160 / 16) * (1 / (2 * 512))) ^ 1 ≤ (2 * (3141593 / 1000000) * (160 / 16) * (1 / (2 * 512))) ^ 1 := pow_le_pow_left₀ (by positivity) (by linarith only [hpi.2]) 1
  intro r hr; refine (hbt r hr).trans ?_
  norm_num [Nat.factorial] at hpow ⊢; linarith only [hpow]
private lemma ft_A_9_u_snd_2 : ∀ k < 161, |(laneInt 80 ft_A_9_up_2 ft_A_9_um_2 k : ℝ) / 2 ^ 64 - SG9.cR k * (2 * π * SG9.sR k * (1 / (2 * 512))) ^ 2 / (Nat.factorial 2 : ℝ)| ≤ ((865199709 : ℝ) / 100000000000000000000000000) := fun k hk => by
  have hap := ft_A_9_a_1; simp only [Bool.and_eq_true] at hap
  have hchk := checkEserStream_of_forall 80 64 2 36893488147419103232 7074237752028440 0 0 0 161 0 0 0 ft_A_9_up_1 ft_A_9_um_1 ft_A_9_up_2 ft_A_9_um_2 (fun r hr => by simpa using checkEserChk_sound 256 80 64 2 36893488147419103232 7074237752028440 0 0 0 1 0 161 0 0 0 _ _ _ _ ft_A_9_u_2 r (by omega) (by omega))
  have hm := mul_idx_scale_sound (by omega : 0 < 2) hchk ft_A_9_alu (u := fun r => SG9.cR r * (2 * π * SG9.sR r * (1 / (2 * 512))) ^ 1 / (Nat.factorial 1 : ℝ)) (δu := ((138886299 : ℝ) / 1000000000000000000000000)) (Mu := (2 : ℝ) ^ 60 / 2 ^ 64 + ((138886299 : ℝ) / 1000000000000000000000000)) ft_A_9_u_snd_1 (fun r hr => abs_exact_le_of_cb (by omega) (by norm_num) hap.1.1.1.1.1.1.1.1.1 hap.1.1.1.1.1.1.1.1.2 (ft_A_9_u_snd_1 r hr)) (by positivity) (by positivity) k hk
  rw [show SG9.cR k * (2 * π * SG9.sR k * (1 / (2 * 512))) ^ 2 / (Nat.factorial 2 : ℝ) = ((0 + (k : ℤ) : ℤ) : ℝ) * (2 * π * (1 / (2 * 512)) / 16) * (SG9.cR k * (2 * π * SG9.sR k * (1 / (2 * 512))) ^ 1 / (Nat.factorial 1 : ℝ)) / (2 : ℕ) by simp only [SG9, SGroup.sR, Nat.zero_add, Nat.factorial_succ, pow_succ]; push_cast; ring]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
  have hkR : (k : ℝ) ≤ 160 := by exact_mod_cast (by omega : k ≤ 160)
  norm_num; linarith only [hkR]
private lemma ft_A_9_T_2 : ∀ r < 8192, |(laneInt 80 ft_A_9_Tp_2 ft_A_9_Tm_2 r : ℝ) / 2 ^ 64 - (∑ k ∈ range 161, I ^ 2 * Complex.ofReal (SG9.cR k * (2 * π * SG9.sR k * (1 / (2 * 512))) ^ 2 / (Nat.factorial 2 : ℝ)) * Complex.exp (2 * π * I * (k : ℂ) * (r : ℂ) / ((8192 : ℕ) : ℂ))).re| ≤ ((158778193 : ℝ) / 500000000000000000) := by
  have hch_bd := ch8192_bd; simp only [Bool.and_eq_true] at hch_bd
  rcases hch_bd with ⟨⟨⟨hcrp_b, hcrm_b⟩, hcip_b⟩, hcim_b⟩
  have ha_c := ft_A_9_a_2; simp only [Bool.and_eq_true] at ha_c
  rcases ha_c with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hup_b, hum_b⟩, harp_b⟩, harm_b⟩, haip_b⟩, haim_b⟩, _⟩, _⟩, hmr⟩, hmi⟩
  have hmrw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 161 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 1 0 161 _ _ _ _ _ _ hmr k (by omega) (by omega))
  have hmiw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 161 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 1 0 161 _ _ _ _ _ _ hmi k (by omega) (by omega))
  have ha_s := mul_real_chirp_sound hmrw hmiw ft_A_9_u_snd_2 (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hup_b hum_b (ft_A_9_u_snd_2 k hk)) (fun k hk => ch8192_sound k (by omega)) (fun k _ => by rw [show π * I * ((k : ℂ) ^ 2) / 8192 = (((π * ((k : ℝ) ^ 2) / 8192 : ℝ) : ℂ)) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]) (by positivity) (by positivity)
  have hL1p : ∑ k ∈ range 161, |SG9.cR k * (2 * π * SG9.sR k * (1 / (2 * 512))) ^ 2 / (Nat.factorial 2 : ℝ)| ≤ ((24472340655939479 : ℝ) / 2 ^ 48) * (2 * π * (160 / 16) * (1 / (2 * 512))) ^ 2 / (Nat.factorial 2 : ℝ) := by
    calc _ ≤ ∑ k ∈ range 161, |SG9.cR k| * ((2 * π * (160 / 16) * (1 / (2 * 512))) ^ 2 / (Nat.factorial 2 : ℝ)) := Finset.sum_le_sum fun k hk => by
          have hsr0 : 0 ≤ SG9.sR k := by unfold SGroup.sR; positivity
          rw [abs_div, abs_mul, abs_pow, abs_of_nonneg (a := 2 * π * SG9.sR k * (1 / (2 * 512))) (by positivity), abs_of_pos (a := (Nat.factorial 2 : ℝ)) (Nat.cast_pos.mpr (Nat.factorial_pos 2)), mul_div_assoc]
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 2) (by positivity)) (abs_nonneg _)
          have hsk : SG9.sR k ≤ (160 : ℝ) / 16 := by simp only [SG9, SGroup.sR, Nat.zero_add]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by have := Finset.mem_range.mp hk; omega : k ≤ 160)) (by positivity)
          have : 0 ≤ π := pi_pos.le; nlinarith only [hsk, this]
      _ = (∑ k ∈ range 161, |SG9.cR k|) * _ := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right SG9_l1 (by positivity)
  have hbt := bluestein_cert_sound (K := 161) (M := 8192) (shift := 160) (lenOut := 8192) (B := 65) (tol := 680564733841876926926749214863536422912) (cs := 256) (chunks := 32) (p := 2) (by omega) (by omega) rfl (by omega) (by norm_num) (by norm_num) (by norm_num) (fun k _ => cb_lane (by omega) (by norm_num) harp_b k) (fun k _ => cb_lane (by omega) (by norm_num) harm_b k) (fun k _ => cb_lane (by omega) (by norm_num) haip_b k) (fun k _ => cb_lane (by omega) (by norm_num) haim_b k) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrp_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrm_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcip_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcim_b d) (Nat.pow_le_pow_right (by omega) (by omega))) ha_s hL1p (fun d hd => ch8192_sound d (by omega)) (fun r hr => by rw [rotChirp_mod4 2]; exact norm_rotChirp_2 (ch8192_sound r (by omega))) (by positivity) (by positivity) ft_A_9_conv_2
  have hpi := pi_bounds
  have hpow : (2 * π * (160 / 16) * (1 / (2 * 512))) ^ 2 ≤ (2 * (3141593 / 1000000) * (160 / 16) * (1 / (2 * 512))) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith only [hpi.2]) 2
  intro r hr; refine (hbt r hr).trans ?_
  norm_num [Nat.factorial] at hpow ⊢; linarith only [hpow]
private lemma ft_A_9_u_snd_3 : ∀ k < 161, |(laneInt 80 ft_A_9_up_3 ft_A_9_um_3 k : ℝ) / 2 ^ 64 - SG9.cR k * (2 * π * SG9.sR k * (1 / (2 * 512))) ^ 3 / (Nat.factorial 3 : ℝ)| ≤ ((160760127 : ℝ) / 500000000000000000000000000) := fun k hk => by
  have hap := ft_A_9_a_2; simp only [Bool.and_eq_true] at hap
  have hchk := checkEserStream_of_forall 80 64 3 55340232221128654848 7074237752028440 0 0 0 161 0 0 0 ft_A_9_up_2 ft_A_9_um_2 ft_A_9_up_3 ft_A_9_um_3 (fun r hr => by simpa using checkEserChk_sound 256 80 64 3 55340232221128654848 7074237752028440 0 0 0 1 0 161 0 0 0 _ _ _ _ ft_A_9_u_3 r (by omega) (by omega))
  have hm := mul_idx_scale_sound (by omega : 0 < 3) hchk ft_A_9_alu (u := fun r => SG9.cR r * (2 * π * SG9.sR r * (1 / (2 * 512))) ^ 2 / (Nat.factorial 2 : ℝ)) (δu := ((865199709 : ℝ) / 100000000000000000000000000)) (Mu := (2 : ℝ) ^ 55 / 2 ^ 64 + ((865199709 : ℝ) / 100000000000000000000000000)) ft_A_9_u_snd_2 (fun r hr => abs_exact_le_of_cb (by omega) (by norm_num) hap.1.1.1.1.1.1.1.1.1 hap.1.1.1.1.1.1.1.1.2 (ft_A_9_u_snd_2 r hr)) (by positivity) (by positivity) k hk
  rw [show SG9.cR k * (2 * π * SG9.sR k * (1 / (2 * 512))) ^ 3 / (Nat.factorial 3 : ℝ) = ((0 + (k : ℤ) : ℤ) : ℝ) * (2 * π * (1 / (2 * 512)) / 16) * (SG9.cR k * (2 * π * SG9.sR k * (1 / (2 * 512))) ^ 2 / (Nat.factorial 2 : ℝ)) / (3 : ℕ) by simp only [SG9, SGroup.sR, Nat.zero_add, Nat.factorial_succ, pow_succ]; push_cast; ring]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
  have hkR : (k : ℝ) ≤ 160 := by exact_mod_cast (by omega : k ≤ 160)
  norm_num; linarith only [hkR]
private lemma ft_A_9_T_3 : ∀ r < 8192, |(laneInt 80 ft_A_9_Tp_3 ft_A_9_Tm_3 r : ℝ) / 2 ^ 64 - (∑ k ∈ range 161, I ^ 3 * Complex.ofReal (SG9.cR k * (2 * π * SG9.sR k * (1 / (2 * 512))) ^ 3 / (Nat.factorial 3 : ℝ)) * Complex.exp (2 * π * I * (k : ℂ) * (r : ℂ) / ((8192 : ℕ) : ℂ))).re| ≤ ((574386299 : ℝ) / 100000000000000000000) := by
  have hch_bd := ch8192_bd; simp only [Bool.and_eq_true] at hch_bd
  rcases hch_bd with ⟨⟨⟨hcrp_b, hcrm_b⟩, hcip_b⟩, hcim_b⟩
  have ha_c := ft_A_9_a_3; simp only [Bool.and_eq_true] at ha_c
  rcases ha_c with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hup_b, hum_b⟩, harp_b⟩, harm_b⟩, haip_b⟩, haim_b⟩, _⟩, _⟩, hmr⟩, hmi⟩
  have hmrw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 161 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 1 0 161 _ _ _ _ _ _ hmr k (by omega) (by omega))
  have hmiw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 161 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 1 0 161 _ _ _ _ _ _ hmi k (by omega) (by omega))
  have ha_s := mul_real_chirp_sound hmrw hmiw ft_A_9_u_snd_3 (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hup_b hum_b (ft_A_9_u_snd_3 k hk)) (fun k hk => ch8192_sound k (by omega)) (fun k _ => by rw [show π * I * ((k : ℂ) ^ 2) / 8192 = (((π * ((k : ℝ) ^ 2) / 8192 : ℝ) : ℂ)) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]) (by positivity) (by positivity)
  have hL1p : ∑ k ∈ range 161, |SG9.cR k * (2 * π * SG9.sR k * (1 / (2 * 512))) ^ 3 / (Nat.factorial 3 : ℝ)| ≤ ((24472340655939479 : ℝ) / 2 ^ 48) * (2 * π * (160 / 16) * (1 / (2 * 512))) ^ 3 / (Nat.factorial 3 : ℝ) := by
    calc _ ≤ ∑ k ∈ range 161, |SG9.cR k| * ((2 * π * (160 / 16) * (1 / (2 * 512))) ^ 3 / (Nat.factorial 3 : ℝ)) := Finset.sum_le_sum fun k hk => by
          have hsr0 : 0 ≤ SG9.sR k := by unfold SGroup.sR; positivity
          rw [abs_div, abs_mul, abs_pow, abs_of_nonneg (a := 2 * π * SG9.sR k * (1 / (2 * 512))) (by positivity), abs_of_pos (a := (Nat.factorial 3 : ℝ)) (Nat.cast_pos.mpr (Nat.factorial_pos 3)), mul_div_assoc]
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 3) (by positivity)) (abs_nonneg _)
          have hsk : SG9.sR k ≤ (160 : ℝ) / 16 := by simp only [SG9, SGroup.sR, Nat.zero_add]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by have := Finset.mem_range.mp hk; omega : k ≤ 160)) (by positivity)
          have : 0 ≤ π := pi_pos.le; nlinarith only [hsk, this]
      _ = (∑ k ∈ range 161, |SG9.cR k|) * _ := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right SG9_l1 (by positivity)
  have hbt := bluestein_cert_sound (K := 161) (M := 8192) (shift := 160) (lenOut := 8192) (B := 65) (tol := 680564733841876926926749214863536422912) (cs := 256) (chunks := 32) (p := 3) (by omega) (by omega) rfl (by omega) (by norm_num) (by norm_num) (by norm_num) (fun k _ => cb_lane (by omega) (by norm_num) harp_b k) (fun k _ => cb_lane (by omega) (by norm_num) harm_b k) (fun k _ => cb_lane (by omega) (by norm_num) haip_b k) (fun k _ => cb_lane (by omega) (by norm_num) haim_b k) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrp_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrm_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcip_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcim_b d) (Nat.pow_le_pow_right (by omega) (by omega))) ha_s hL1p (fun d hd => ch8192_sound d (by omega)) (fun r hr => by rw [rotChirp_mod4 3]; exact norm_rotChirp_3 (ch8192_sound r (by omega))) (by positivity) (by positivity) ft_A_9_conv_3
  have hpi := pi_bounds
  have hpow : (2 * π * (160 / 16) * (1 / (2 * 512))) ^ 3 ≤ (2 * (3141593 / 1000000) * (160 / 16) * (1 / (2 * 512))) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith only [hpi.2]) 3
  intro r hr; refine (hbt r hr).trans ?_
  norm_num [Nat.factorial] at hpow ⊢; linarith only [hpow]
private lemma ft_A_9_u_snd_4 : ∀ k < 161, |(laneInt 80 ft_A_9_up_4 ft_A_9_um_4 k : ℝ) / 2 ^ 64 - SG9.cR k * (2 * π * SG9.sR k * (1 / (2 * 512))) ^ 4 / (Nat.factorial 4 : ℝ)| ≤ ((116621079 : ℝ) / 2500000000000000000000000000) := fun k hk => by
  have hap := ft_A_9_a_3; simp only [Bool.and_eq_true] at hap
  have hchk := checkEserStream_of_forall 80 64 4 55340232221128654848 7074237752028440 0 0 0 161 0 0 0 ft_A_9_up_3 ft_A_9_um_3 ft_A_9_up_4 ft_A_9_um_4 (fun r hr => by simpa using checkEserChk_sound 256 80 64 4 55340232221128654848 7074237752028440 0 0 0 1 0 161 0 0 0 _ _ _ _ ft_A_9_u_4 r (by omega) (by omega))
  have hm := mul_idx_scale_sound (by omega : 0 < 4) hchk ft_A_9_alu (u := fun r => SG9.cR r * (2 * π * SG9.sR r * (1 / (2 * 512))) ^ 3 / (Nat.factorial 3 : ℝ)) (δu := ((160760127 : ℝ) / 500000000000000000000000000)) (Mu := (2 : ℝ) ^ 49 / 2 ^ 64 + ((160760127 : ℝ) / 500000000000000000000000000)) ft_A_9_u_snd_3 (fun r hr => abs_exact_le_of_cb (by omega) (by norm_num) hap.1.1.1.1.1.1.1.1.1 hap.1.1.1.1.1.1.1.1.2 (ft_A_9_u_snd_3 r hr)) (by positivity) (by positivity) k hk
  rw [show SG9.cR k * (2 * π * SG9.sR k * (1 / (2 * 512))) ^ 4 / (Nat.factorial 4 : ℝ) = ((0 + (k : ℤ) : ℤ) : ℝ) * (2 * π * (1 / (2 * 512)) / 16) * (SG9.cR k * (2 * π * SG9.sR k * (1 / (2 * 512))) ^ 3 / (Nat.factorial 3 : ℝ)) / (4 : ℕ) by simp only [SG9, SGroup.sR, Nat.zero_add, Nat.factorial_succ, pow_succ]; push_cast; ring]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
  have hkR : (k : ℝ) ≤ 160 := by exact_mod_cast (by omega : k ≤ 160)
  norm_num; linarith only [hkR]
private lemma ft_A_9_T_4 : ∀ r < 8192, |(laneInt 80 ft_A_9_Tp_4 ft_A_9_Tm_4 r : ℝ) / 2 ^ 64 - (∑ k ∈ range 161, I ^ 4 * Complex.ofReal (SG9.cR k * (2 * π * SG9.sR k * (1 / (2 * 512))) ^ 4 / (Nat.factorial 4 : ℝ)) * Complex.exp (2 * π * I * (k : ℂ) * (r : ℂ) / ((8192 : ℕ) : ℂ))).re| ≤ ((888442877 : ℝ) / 10000000000000000000000) := by
  have hch_bd := ch8192_bd; simp only [Bool.and_eq_true] at hch_bd
  rcases hch_bd with ⟨⟨⟨hcrp_b, hcrm_b⟩, hcip_b⟩, hcim_b⟩
  have ha_c := ft_A_9_a_4; simp only [Bool.and_eq_true] at ha_c
  rcases ha_c with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hup_b, hum_b⟩, harp_b⟩, harm_b⟩, haip_b⟩, haim_b⟩, _⟩, _⟩, hmr⟩, hmi⟩
  have hmrw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 161 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 1 0 161 _ _ _ _ _ _ hmr k (by omega) (by omega))
  have hmiw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 161 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 1 0 161 _ _ _ _ _ _ hmi k (by omega) (by omega))
  have ha_s := mul_real_chirp_sound hmrw hmiw ft_A_9_u_snd_4 (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hup_b hum_b (ft_A_9_u_snd_4 k hk)) (fun k hk => ch8192_sound k (by omega)) (fun k _ => by rw [show π * I * ((k : ℂ) ^ 2) / 8192 = (((π * ((k : ℝ) ^ 2) / 8192 : ℝ) : ℂ)) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]) (by positivity) (by positivity)
  have hL1p : ∑ k ∈ range 161, |SG9.cR k * (2 * π * SG9.sR k * (1 / (2 * 512))) ^ 4 / (Nat.factorial 4 : ℝ)| ≤ ((24472340655939479 : ℝ) / 2 ^ 48) * (2 * π * (160 / 16) * (1 / (2 * 512))) ^ 4 / (Nat.factorial 4 : ℝ) := by
    calc _ ≤ ∑ k ∈ range 161, |SG9.cR k| * ((2 * π * (160 / 16) * (1 / (2 * 512))) ^ 4 / (Nat.factorial 4 : ℝ)) := Finset.sum_le_sum fun k hk => by
          have hsr0 : 0 ≤ SG9.sR k := by unfold SGroup.sR; positivity
          rw [abs_div, abs_mul, abs_pow, abs_of_nonneg (a := 2 * π * SG9.sR k * (1 / (2 * 512))) (by positivity), abs_of_pos (a := (Nat.factorial 4 : ℝ)) (Nat.cast_pos.mpr (Nat.factorial_pos 4)), mul_div_assoc]
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 4) (by positivity)) (abs_nonneg _)
          have hsk : SG9.sR k ≤ (160 : ℝ) / 16 := by simp only [SG9, SGroup.sR, Nat.zero_add]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by have := Finset.mem_range.mp hk; omega : k ≤ 160)) (by positivity)
          have : 0 ≤ π := pi_pos.le; nlinarith only [hsk, this]
      _ = (∑ k ∈ range 161, |SG9.cR k|) * _ := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right SG9_l1 (by positivity)
  have hbt := bluestein_cert_sound (K := 161) (M := 8192) (shift := 160) (lenOut := 8192) (B := 65) (tol := 680564733841876926926749214863536422912) (cs := 256) (chunks := 32) (p := 4) (by omega) (by omega) rfl (by omega) (by norm_num) (by norm_num) (by norm_num) (fun k _ => cb_lane (by omega) (by norm_num) harp_b k) (fun k _ => cb_lane (by omega) (by norm_num) harm_b k) (fun k _ => cb_lane (by omega) (by norm_num) haip_b k) (fun k _ => cb_lane (by omega) (by norm_num) haim_b k) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrp_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrm_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcip_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcim_b d) (Nat.pow_le_pow_right (by omega) (by omega))) ha_s hL1p (fun d hd => ch8192_sound d (by omega)) (fun r hr => by rw [rotChirp_mod4 4]; exact norm_rotChirp_0 (ch8192_sound r (by omega))) (by positivity) (by positivity) ft_A_9_conv_4
  have hpi := pi_bounds
  have hpow : (2 * π * (160 / 16) * (1 / (2 * 512))) ^ 4 ≤ (2 * (3141593 / 1000000) * (160 / 16) * (1 / (2 * 512))) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith only [hpi.2]) 4
  intro r hr; refine (hbt r hr).trans ?_
  norm_num [Nat.factorial] at hpow ⊢; linarith only [hpow]
private lemma ft_A_9_u_snd_5 : ∀ k < 161, |(laneInt 80 ft_A_9_up_5 ft_A_9_um_5 k : ℝ) / 2 ^ 64 - SG9.cR k * (2 * π * SG9.sR k * (1 / (2 * 512))) ^ 5 / (Nat.factorial 5 : ℝ)| ≤ ((219768921 : ℝ) / 5000000000000000000000000000) := fun k hk => by
  have hap := ft_A_9_a_4; simp only [Bool.and_eq_true] at hap
  have hchk := checkEserStream_of_forall 80 64 5 73786976294838206464 7074237752028440 0 0 0 161 0 0 0 ft_A_9_up_4 ft_A_9_um_4 ft_A_9_up_5 ft_A_9_um_5 (fun r hr => by simpa using checkEserChk_sound 256 80 64 5 73786976294838206464 7074237752028440 0 0 0 1 0 161 0 0 0 _ _ _ _ ft_A_9_u_5 r (by omega) (by omega))
  have hm := mul_idx_scale_sound (by omega : 0 < 5) hchk ft_A_9_alu (u := fun r => SG9.cR r * (2 * π * SG9.sR r * (1 / (2 * 512))) ^ 4 / (Nat.factorial 4 : ℝ)) (δu := ((116621079 : ℝ) / 2500000000000000000000000000)) (Mu := (2 : ℝ) ^ 43 / 2 ^ 64 + ((116621079 : ℝ) / 2500000000000000000000000000)) ft_A_9_u_snd_4 (fun r hr => abs_exact_le_of_cb (by omega) (by norm_num) hap.1.1.1.1.1.1.1.1.1 hap.1.1.1.1.1.1.1.1.2 (ft_A_9_u_snd_4 r hr)) (by positivity) (by positivity) k hk
  rw [show SG9.cR k * (2 * π * SG9.sR k * (1 / (2 * 512))) ^ 5 / (Nat.factorial 5 : ℝ) = ((0 + (k : ℤ) : ℤ) : ℝ) * (2 * π * (1 / (2 * 512)) / 16) * (SG9.cR k * (2 * π * SG9.sR k * (1 / (2 * 512))) ^ 4 / (Nat.factorial 4 : ℝ)) / (5 : ℕ) by simp only [SG9, SGroup.sR, Nat.zero_add, Nat.factorial_succ, pow_succ]; push_cast; ring]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
  have hkR : (k : ℝ) ≤ 160 := by exact_mod_cast (by omega : k ≤ 160)
  norm_num; linarith only [hkR]
private lemma ft_A_9_T_5 : ∀ r < 8192, |(laneInt 80 ft_A_9_Tp_5 ft_A_9_Tm_5 r : ℝ) / 2 ^ 64 - (∑ k ∈ range 161, I ^ 5 * Complex.ofReal (SG9.cR k * (2 * π * SG9.sR k * (1 / (2 * 512))) ^ 5 / (Nat.factorial 5 : ℝ)) * Complex.exp (2 * π * I * (k : ℂ) * (r : ℂ) / ((8192 : ℕ) : ℂ))).re| ≤ ((962465931 : ℝ) / 1000000000000000000000000) := by
  have hch_bd := ch8192_bd; simp only [Bool.and_eq_true] at hch_bd
  rcases hch_bd with ⟨⟨⟨hcrp_b, hcrm_b⟩, hcip_b⟩, hcim_b⟩
  have ha_c := ft_A_9_a_5; simp only [Bool.and_eq_true] at ha_c
  rcases ha_c with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hup_b, hum_b⟩, harp_b⟩, harm_b⟩, haip_b⟩, haim_b⟩, _⟩, _⟩, hmr⟩, hmi⟩
  have hmrw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 161 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 1 0 161 _ _ _ _ _ _ hmr k (by omega) (by omega))
  have hmiw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 161 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 1 0 161 _ _ _ _ _ _ hmi k (by omega) (by omega))
  have ha_s := mul_real_chirp_sound hmrw hmiw ft_A_9_u_snd_5 (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hup_b hum_b (ft_A_9_u_snd_5 k hk)) (fun k hk => ch8192_sound k (by omega)) (fun k _ => by rw [show π * I * ((k : ℂ) ^ 2) / 8192 = (((π * ((k : ℝ) ^ 2) / 8192 : ℝ) : ℂ)) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]) (by positivity) (by positivity)
  have hL1p : ∑ k ∈ range 161, |SG9.cR k * (2 * π * SG9.sR k * (1 / (2 * 512))) ^ 5 / (Nat.factorial 5 : ℝ)| ≤ ((24472340655939479 : ℝ) / 2 ^ 48) * (2 * π * (160 / 16) * (1 / (2 * 512))) ^ 5 / (Nat.factorial 5 : ℝ) := by
    calc _ ≤ ∑ k ∈ range 161, |SG9.cR k| * ((2 * π * (160 / 16) * (1 / (2 * 512))) ^ 5 / (Nat.factorial 5 : ℝ)) := Finset.sum_le_sum fun k hk => by
          have hsr0 : 0 ≤ SG9.sR k := by unfold SGroup.sR; positivity
          rw [abs_div, abs_mul, abs_pow, abs_of_nonneg (a := 2 * π * SG9.sR k * (1 / (2 * 512))) (by positivity), abs_of_pos (a := (Nat.factorial 5 : ℝ)) (Nat.cast_pos.mpr (Nat.factorial_pos 5)), mul_div_assoc]
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 5) (by positivity)) (abs_nonneg _)
          have hsk : SG9.sR k ≤ (160 : ℝ) / 16 := by simp only [SG9, SGroup.sR, Nat.zero_add]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by have := Finset.mem_range.mp hk; omega : k ≤ 160)) (by positivity)
          have : 0 ≤ π := pi_pos.le; nlinarith only [hsk, this]
      _ = (∑ k ∈ range 161, |SG9.cR k|) * _ := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right SG9_l1 (by positivity)
  have hbt := bluestein_cert_sound (K := 161) (M := 8192) (shift := 160) (lenOut := 8192) (B := 65) (tol := 680564733841876926926749214863536422912) (cs := 256) (chunks := 32) (p := 5) (by omega) (by omega) rfl (by omega) (by norm_num) (by norm_num) (by norm_num) (fun k _ => cb_lane (by omega) (by norm_num) harp_b k) (fun k _ => cb_lane (by omega) (by norm_num) harm_b k) (fun k _ => cb_lane (by omega) (by norm_num) haip_b k) (fun k _ => cb_lane (by omega) (by norm_num) haim_b k) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrp_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrm_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcip_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcim_b d) (Nat.pow_le_pow_right (by omega) (by omega))) ha_s hL1p (fun d hd => ch8192_sound d (by omega)) (fun r hr => by rw [rotChirp_mod4 5]; exact norm_rotChirp_1 (ch8192_sound r (by omega))) (by positivity) (by positivity) ft_A_9_conv_5
  have hpi := pi_bounds
  have hpow : (2 * π * (160 / 16) * (1 / (2 * 512))) ^ 5 ≤ (2 * (3141593 / 1000000) * (160 / 16) * (1 / (2 * 512))) ^ 5 := pow_le_pow_left₀ (by positivity) (by linarith only [hpi.2]) 5
  intro r hr; refine (hbt r hr).trans ?_
  norm_num [Nat.factorial] at hpow ⊢; linarith only [hpow]
theorem ft_A_9_sound {j : ℕ} (hj1 : 282 ≤ j) (hj2 : j < 8192) {u : ℝ} (hu : |u| ≤ 1) :
    |SG9.fourier ((j : ℝ) / 512 + u / (2 * 512)) -
      ∑ i ∈ range (14 + 1), (∑ q ∈ range (i + 1),
        (if q < 4 then (laneInt 80 (ev_A_9_EpFn q) (ev_A_9_EmFn q) (j - 282) : ℝ) / 2 ^ 64 else 0) *
        (if i - q < 6 then (laneInt 80 (ft_A_9_TpFn (i - q)) (ft_A_9_TmFn (i - q)) (j % 8192) : ℝ) / 2 ^ 64 else 0)) * u ^ i| ≤ ((4923454863 : ℝ) / 100000000000000000) := by
  have hpi := pi_bounds; have ha0 : 0 < SG9.aR := by norm_num [SG9, SGroup.aR]
  have henv := env_taylor_sound (a := SG9.aR) (η := 1 / (2 * 512)) (A := ((383511 : ℝ) / 500000000)) (B := ((58523 : ℝ) / 2500000000000)) (ylo := ((563 : ℝ) / 1024)) (y0 := (j : ℝ) / 512) (mE := 3) (Ep := ev_A_9_EpFn) (Em := ev_A_9_EmFn) (δE := fun q => match q with | 0 => ((203823767 : ℝ) / 5000000000000000000) | 1 => ((330386061 : ℝ) / 10000000000000000000000) | 2 => ((69469027 : ℝ) / 5000000000000000000000000) | 3 => ((583038307 : ℝ) / 10000000000000000000000000000) | _ => 0) ha0 (by positivity) (by norm_num) (by (have hjR : (282 : ℝ) ≤ j := by exact_mod_cast hj1); linarith only [hjR]) (fun x hx => by (have hjR : (j : ℝ) ≤ 8191 := by exact_mod_cast (by omega : j ≤ 8191)); (have hx0 : 0 ≤ x := by (have hj0R : (282 : ℝ) ≤ j := by exact_mod_cast hj1); linarith only [hx.1, hj0R]); (have hxb : x ≤ (8191 : ℝ) / 512 + 1 / (2 * 512) := by linarith only [hx.2, hjR]); rw [abs_of_nonneg (by positivity)]; simp only [SG9, SGroup.aR]; push_cast; nlinarith only [hxb, hx0, hpi.2, pi_pos]) (by simp only [SG9, SGroup.aR]; push_cast; linarith only [hpi.2]) (j - 282) (fun q hq => by match q with | 0 => rw [env_eq_base SG9.aR 512 282 (j - 282) j 0 (by omega)]; exact ev_A_9_E_0 (j - 282) (by omega) | 1 => rw [env_eq_base SG9.aR 512 282 (j - 282) j 1 (by omega)]; exact ev_A_9_E_1 (j - 282) (by omega) | 2 => rw [env_eq_base SG9.aR 512 282 (j - 282) j 2 (by omega)]; exact ev_A_9_E_2 (j - 282) (by omega) | 3 => rw [env_eq_base SG9.aR 512 282 (j - 282) j 3 (by omega)]; exact ev_A_9_E_3 (j - 282) (by omega) | _ + 4 => omega) hu
  have hecE : ecoef ((383511 : ℝ) / 500000000) ((58523 : ℝ) / 2500000000000) (3 + 1) ≤ ((2158191 : ℝ) / 100000000000000000000) := by simpa using ecoef_le_of_rat ((383511 : ℚ) / 500000000) ((58523 : ℚ) / 2500000000000) ((2158191 : ℚ) / 100000000000000000000) (3 + 1) (by decide +kernel)
  have hey : Real.exp (-π * (((563 : ℝ) / 1024)) ^ 2 / SG9.aR) ≤ ((20051 : ℝ) / 20000) := by
    have h := exp_pi_le (by omega : 0 < 134217728) (by positivity : 0 < 20000) c_ev_A_9_eylo; push_cast at h
    rw [show -π * (((563 : ℝ) / 1024)) ^ 2 / SG9.aR = π * ((((-316969) : ℝ) / 134217728)) by simp [SG9, SGroup.aR]; ring]; exact h
  have htrig := group_fourier_taylor (G := SG9) (Q := 512) (M := 8192) (mT := 5) (η := 1 / (2 * 512)) (smax := 160 / 16) (Tp := ft_A_9_TpFn) (Tm := ft_A_9_TmFn) (δT := fun p => match p with | 0 => ((165700247 : ℝ) / 1000000000000000) | 1 => ((102581387 : ℝ) / 10000000000000000) | 2 => ((158778193 : ℝ) / 500000000000000000) | 3 => ((574386299 : ℝ) / 100000000000000000000) | 4 => ((888442877 : ℝ) / 10000000000000000000000) | 5 => ((962465931 : ℝ) / 1000000000000000000000000) | _ => 0) rfl (by omega) (by norm_num [SG9]) (by norm_num [SG9]) (by positivity) (by norm_num) SG9_l1 (fun k hk => by simp only [SG9, SGroup.sR, Nat.zero_add]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by (dsimp [SG9] at hk); omega : k ≤ 160)) (by positivity)) j (fun p hp => by (have hmod : j % 8192 < 8192 := by exact Nat.mod_lt j (by omega)); match p with | 0 => exact ft_A_9_T_0 (j % 8192) hmod | 1 => exact ft_A_9_T_1 (j % 8192) hmod | 2 => exact ft_A_9_T_2 (j % 8192) hmod | 3 => exact ft_A_9_T_3 (j % 8192) hmod | 4 => exact ft_A_9_T_4 (j % 8192) hmod | 5 => exact ft_A_9_T_5 (j % 8192) hmod | _ + 6 => omega) hu
  have hfg := fourier_group_prod_err (G := SG9) (m := 14) (mE := 3) (mT := 5) (Q := 512) (M := 8192) (j := j) (t := j - 282) (η := 1 / (2 * 512)) (Emax := ∑ q ∈ range (3 + 1), (fun q => match q with | 0 => (2 : ℝ) ^ 62 / 2 ^ 64 | 1 => (2 : ℝ) ^ 49 / 2 ^ 64 | 2 => (2 : ℝ) ^ 37 / 2 ^ 64 | 3 => (2 : ℝ) ^ 23 / 2 ^ 64 | _ => 0) q) (Ebd := fun q => match q with | 0 => (2 : ℝ) ^ 62 / 2 ^ 64 | 1 => (2 : ℝ) ^ 49 / 2 ^ 64 | 2 => (2 : ℝ) ^ 37 / 2 ^ 64 | 3 => (2 : ℝ) ^ 23 / 2 ^ 64 | _ => 0) (Tbd := fun r => match r with | 0 => (2 : ℝ) ^ 70 / 2 ^ 64 | 1 => (2 : ℝ) ^ 65 / 2 ^ 64 | 2 => (2 : ℝ) ^ 60 / 2 ^ 64 | 3 => (2 : ℝ) ^ 54 / 2 ^ 64 | 4 => (2 : ℝ) ^ 47 / 2 ^ 64 | 5 => (2 : ℝ) ^ 40 / 2 ^ 64 | _ => 0) hu ((abs_nonneg _).trans henv) ((abs_nonneg _).trans htrig) (by simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]; norm_num) SG9_l1 henv htrig (fun q hq => by match q with | 0 => have hb := ev_A_9_bd_0; simp only [Bool.and_eq_true] at hb; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]; exact div_le_div_of_nonneg_right (cb_laneInt_abs (by omega) (by norm_num) hb.1 hb.2 _) (by positivity) | 1 => have hb := ev_A_9_bd_1; simp only [Bool.and_eq_true] at hb; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]; exact div_le_div_of_nonneg_right (cb_laneInt_abs (by omega) (by norm_num) hb.1 hb.2 _) (by positivity) | 2 => have hb := ev_A_9_bd_2; simp only [Bool.and_eq_true] at hb; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]; exact div_le_div_of_nonneg_right (cb_laneInt_abs (by omega) (by norm_num) hb.1 hb.2 _) (by positivity) | 3 => have hb := ev_A_9_bd_3; simp only [Bool.and_eq_true] at hb; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]; exact div_le_div_of_nonneg_right (cb_laneInt_abs (by omega) (by norm_num) hb.1 hb.2 _) (by positivity) | _ + 4 => omega) (fun r hr => by match r with | 0 => have hb := ft_A_9_a_0; simp only [Bool.and_eq_true] at hb; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]; exact div_le_div_of_nonneg_right (cb_laneInt_abs (by omega) (by norm_num) hb.1.1.1.2 hb.1.1.2 _) (by positivity) | 1 => have hb := ft_A_9_a_1; simp only [Bool.and_eq_true] at hb; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]; exact div_le_div_of_nonneg_right (cb_laneInt_abs (by omega) (by norm_num) hb.1.1.1.2 hb.1.1.2 _) (by positivity) | 2 => have hb := ft_A_9_a_2; simp only [Bool.and_eq_true] at hb; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]; exact div_le_div_of_nonneg_right (cb_laneInt_abs (by omega) (by norm_num) hb.1.1.1.2 hb.1.1.2 _) (by positivity) | 3 => have hb := ft_A_9_a_3; simp only [Bool.and_eq_true] at hb; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]; exact div_le_div_of_nonneg_right (cb_laneInt_abs (by omega) (by norm_num) hb.1.1.1.2 hb.1.1.2 _) (by positivity) | 4 => have hb := ft_A_9_a_4; simp only [Bool.and_eq_true] at hb; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]; exact div_le_div_of_nonneg_right (cb_laneInt_abs (by omega) (by norm_num) hb.1.1.1.2 hb.1.1.2 _) (by positivity) | 5 => have hb := ft_A_9_a_5; simp only [Bool.and_eq_true] at hb; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]; exact div_le_div_of_nonneg_right (cb_laneInt_abs (by omega) (by norm_num) hb.1.1.1.2 hb.1.1.2 _) (by positivity) | _ + 6 => omega) le_rfl
  rw [show u / (2 * (512 : ℝ)) = 1 / (2 * 512) * u by ring]
  refine hfg.trans ?_
  have hpowT : (2 * π * (160 / 16) * (1 / (2 * 512))) ^ (5 + 1) ≤ (2 * (3141593 / 1000000) * (160 / 16) * (1 / (2 * 512))) ^ (5 + 1) := pow_le_pow_left₀ (by positivity) (by linarith only [hpi.2]) (5 + 1)
  have hsq_le : 2 / Real.sqrt SG9.aR ≤ (3260954456333195553 + 1 : ℝ) / 2 ^ 64 := by linarith only [(abs_le.mp isq_9_near).1]
  have hprod1 : 2 / Real.sqrt SG9.aR * Real.exp (-π * (((563 : ℝ) / 1024)) ^ 2 / SG9.aR) ≤ ((3260954456333195553 + 1 : ℝ) / 2 ^ 64) * ((20051 : ℝ) / 20000) := mul_le_mul hsq_le hey (Real.exp_nonneg _) (by positivity)
  have hprod2 : 2 / Real.sqrt SG9.aR * Real.exp (-π * (((563 : ℝ) / 1024)) ^ 2 / SG9.aR) * ecoef ((383511 : ℝ) / 500000000) ((58523 : ℝ) / 2500000000000) (3 + 1) ≤ ((3260954456333195553 + 1 : ℝ) / 2 ^ 64) * ((20051 : ℝ) / 20000) * ((2158191 : ℝ) / 100000000000000000000) := mul_le_mul hprod1 hecE (ecoef_nonneg (by norm_num) (by norm_num) (3 + 1)) (by positivity)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [Nat.factorial] at hpowT hprod2 ⊢; linarith only [hpowT, hprod2]

end SignUnc.Swar
