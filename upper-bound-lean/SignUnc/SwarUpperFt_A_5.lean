module

public import SignUnc.SwarUpperBase
public import SUCert.SwarEnv_A_10
public import SUCert.SwarFt_A_10_0
public import SUCert.SwarEnv_A_11
public import SUCert.SwarFt_A_11_0
import SignUnc.SwarUpperFt_A_0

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

noncomputable def ev_A_10_EpFn : ℕ → ℕ | 0 => ev_A_10_Ep_0 | 1 => ev_A_10_Ep_1 | 2 => ev_A_10_Ep_2 | _ => 0
noncomputable def ev_A_10_EmFn : ℕ → ℕ | 0 => ev_A_10_Em_0 | 1 => ev_A_10_Em_1 | 2 => ev_A_10_Em_2 | _ => 0
noncomputable def ft_A_10_TpFn : ℕ → ℕ | 0 => ft_A_10_Tp_0 | 1 => ft_A_10_Tp_1 | 2 => ft_A_10_Tp_2 | 3 => ft_A_10_Tp_3 | 4 => ft_A_10_Tp_4 | _ => 0
noncomputable def ft_A_10_TmFn : ℕ → ℕ | 0 => ft_A_10_Tm_0 | 1 => ft_A_10_Tm_1 | 2 => ft_A_10_Tm_2 | 3 => ft_A_10_Tm_3 | 4 => ft_A_10_Tm_4 | _ => 0
private lemma ev_A_10_E_0 : ∀ k < 7910, |(laneInt 80 ev_A_10_Ep_0 ev_A_10_Em_0 k : ℝ) / 2 ^ 64 - 2 / Real.sqrt SG10.aR * Real.exp (-π * (1 / SG10.aR) * (((282 + k : ℤ) : ℝ) / 512) ^ 2) * ecoef ((((282 + k : ℤ) : ℝ)) * (-2 * π * (1 / SG10.aR) * (1 / (2 * 512)) / 512)) (-π * (1 / SG10.aR) * (1 / (2 * 512)) ^ 2) 0| ≤ ((288250339 : ℝ) / 10000000000000000000) := by
  have hrec := ev_A_10_rec; simp only [Bool.and_eq_true, beq_iff_eq] at hrec
  rcases hrec with ⟨⟨⟨⟨he0e, hd0e⟩, hdchk⟩, hechk⟩, hscchk⟩
  have he0 := exp_pi_near (by omega : 0 < 16777216) c_ev_A_10_e0
  have hd0 := exp_pi_near (by omega : 0 < 67108864) c_ev_A_10_d0
  have hw := exp_pi_near (by omega : 0 < 33554432) c_ev_A_10_w
  have hdw := checkScaleConstW_of_forall 80 80 18446742346600806289 0 64 36893488147419103232 7909 _ 0 _ 0 (fun k hk => by simpa using checkScaleConstChk_sound 256 80 80 18446742346600806289 0 64 36893488147419103232 31 0 7909 _ 0 _ 0 hdchk k (by omega) (by omega))
  have hew := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 7909 _ 0 _ 0 _ 0 (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 31 0 7909 _ 0 _ 0 _ 0 hechk k (by omega) (by omega))
  have hsc := checkScaleConstW_of_forall 80 80 2305843009213693952 0 64 36893488147419103232 7910 _ 0 _ 0 (fun k hk => by simpa using checkScaleConstChk_sound 256 80 80 2305843009213693952 0 64 36893488147419103232 31 0 7910 _ 0 _ 0 hscchk k (by omega) (by omega))
  have her := exp_rec_cert_sound (W := 80) (P := 64) (N := 7909) (tol := 36893488147419103232) (c := 1 / SG10.aR) (y0 := 282 / 512) (Δ := 1 / 512) (e0 := 16 / 2 ^ 64) (ew := 16 / 2 ^ 64) (by norm_num [SG10, SGroup.aR]) (by norm_num) (by norm_num) (by positivity) (by positivity) (by rw [he0e]; convert he0 using 3; simp [SG10, SGroup.aR]; ring) (by rw [hd0e]; convert hd0 using 3; simp [SG10, SGroup.aR]; ring) (by convert hw using 3; simp [SG10, SGroup.aR]; ring) hdw hew (by norm_num) (by norm_num)
  have hisq := isq_10_near
  have ha0 : 0 < SG10.aR := by norm_num [SG10, SGroup.aR]
  have hMc : |2 / Real.sqrt SG10.aR| ≤ (2305843009213693952 + 1 : ℝ) / 2 ^ 64 := by rw [abs_of_pos (by positivity)]; linarith only [(abs_le.mp hisq).1]
  have hss := scale_const_stream_sound hsc (by simpa using hisq) hMc (x := fun k => Real.exp (-π * (1 / SG10.aR) * ((282 : ℝ) / 512 + k * (1 / 512)) ^ 2)) (δx := 16 / 2 ^ 64 + (7909 : ℝ) * (2 * (16 / 2 ^ 64 + (7909 : ℝ) * (2 * (16 / 2 ^ 64) + (36893488147419103232 : ℝ) / 2 ^ 128)) + (36893488147419103232 : ℝ) / 2 ^ 128)) (fun k hk => by have h := her k (by omega); simp only [laneInt, lane_zero, Nat.cast_zero, sub_zero] at h ⊢; exact h.trans (by (have hkR : (k : ℝ) ≤ 7909 := by exact_mod_cast (by omega : k ≤ 7909)); push_cast; linarith only [hkR])) (by positivity) (by positivity)
  intro k hk; have hs := hss k hk; simp only [ev_A_10_Em_0, laneInt, lane_zero, Nat.cast_zero, sub_zero] at hs ⊢
  have hex1 : |Real.exp (-π * (1 / SG10.aR) * ((282 : ℝ) / 512 + k * (1 / 512)) ^ 2)| ≤ 1 := by rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.mpr (by rw [show -π * (1 / SG10.aR) * ((282 : ℝ) / 512 + k * (1 / 512)) ^ 2 = -(π * (1 / SG10.aR) * ((282 : ℝ) / 512 + k * (1 / 512)) ^ 2) by ring]; exact neg_nonpos.mpr (by positivity))
  simp only [ecoef_zero, mul_one, Int.cast_add, Int.cast_natCast, Int.cast_ofNat, show ((282 : ℝ) + k) / 512 = (282 : ℝ) / 512 + k * (1 / 512) by ring]
  exact hs.trans (by push_cast; linarith only [hex1])
private lemma ev_A_10_al : |(((0 : ℤ) - 863554413089 : ℤ) : ℝ) / 2 ^ 64 - (-2 * π * (1 / SG10.aR) * (1 / (2 * 512)) / 512)| ≤ 16 / 2 ^ 64 := by have h := pi_mul_near (by omega : 0 < 67108864) c_ev_A_10_al; convert h using 2; simp [SG10, SGroup.aR]; ring
private lemma ev_A_10_tb : |(((0 : ℤ) - 431777206545 : ℤ) : ℝ) / 2 ^ 64 - 2 * (-π * (1 / SG10.aR) * (1 / (2 * 512)) ^ 2)| ≤ 16 / 2 ^ 64 := by have h := pi_mul_near (by omega : 0 < 134217728) c_ev_A_10_tb; convert h using 2; simp [SG10, SGroup.aR]; ring
private lemma ev_A_10_E_1 : ∀ k < 7910, |(laneInt 80 ev_A_10_Ep_1 ev_A_10_Em_1 k : ℝ) / 2 ^ 64 - 2 / Real.sqrt SG10.aR * Real.exp (-π * (1 / SG10.aR) * (((282 + k : ℤ) : ℝ) / 512) ^ 2) * ecoef ((((282 + k : ℤ) : ℝ)) * (-2 * π * (1 / SG10.aR) * (1 / (2 * 512)) / 512)) (-π * (1 / SG10.aR) * (1 / (2 * 512)) ^ 2) 1| ≤ ((119410911 : ℝ) / 10000000000000000000000) := fun k hk => by
  have hb0 := ev_A_10_bd_0; simp only [Bool.and_eq_true] at hb0
  have hchk := checkEserStream_of_forall 80 64 1 36893488147419103232 0 863554413089 0 0 7910 282 0 0 ev_A_10_Ep_0 0 ev_A_10_Ep_1 ev_A_10_Em_1 (fun r hr => by simpa using checkEserChk_sound 256 80 64 1 36893488147419103232 0 863554413089 0 0 31 0 7910 282 0 0 _ _ _ _ ev_A_10_eser_1 r (by omega) (by omega))
  have hm := mul_idx_scale_sound (by omega : 0 < 1) hchk ev_A_10_al (u := fun r => 2 / Real.sqrt SG10.aR * Real.exp (-π * (1 / SG10.aR) * (((282 + r : ℤ) : ℝ) / 512) ^ 2)) (δu := ((288250339 : ℝ) / 10000000000000000000)) (Mu := (2 : ℝ) ^ 61 / 2 ^ 64 + ((288250339 : ℝ) / 10000000000000000000)) (fun r hr => by simpa [ev_A_10_Em_0, ecoef_zero] using ev_A_10_E_0 r hr) (fun r hr => abs_exact_le_of_cb (by omega) (by norm_num) hb0.1 hb0.2 (by simpa [ecoef_zero] using ev_A_10_E_0 r hr)) (by positivity) (by positivity) k hk
  rw [show 2 / Real.sqrt SG10.aR * Real.exp (-π * (1 / SG10.aR) * (((282 + k : ℤ) : ℝ) / 512) ^ 2) * ecoef ((((282 + k : ℤ) : ℝ)) * (-2 * π * (1 / SG10.aR) * (1 / (2 * 512)) / 512)) (-π * (1 / SG10.aR) * (1 / (2 * 512)) ^ 2) 1 = (((282 + k : ℤ) : ℝ)) * (-2 * π * (1 / SG10.aR) * (1 / (2 * 512)) / 512) * (2 / Real.sqrt SG10.aR * Real.exp (-π * (1 / SG10.aR) * (((282 + k : ℤ) : ℝ) / 512) ^ 2)) / (1 : ℕ) by simp [ecoef]; ring]
  refine hm.trans ?_
  have hkR : (k : ℝ) ≤ 7909 := by exact_mod_cast (by omega : k ≤ 7909)
  simp only [Int.cast_add, Int.cast_ofNat, Int.cast_natCast, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (282 : ℝ) + k)]
  norm_num; linarith only [hkR]
private lemma ev_A_10_E_2 : ∀ k < 7910, |(laneInt 80 ev_A_10_Ep_2 ev_A_10_Em_2 k : ℝ) / 2 ^ 64 - 2 / Real.sqrt SG10.aR * Real.exp (-π * (1 / SG10.aR) * (((282 + k : ℤ) : ℝ) / 512) ^ 2) * ecoef ((((282 + k : ℤ) : ℝ)) * (-2 * π * (1 / SG10.aR) * (1 / (2 * 512)) / 512)) (-π * (1 / SG10.aR) * (1 / (2 * 512)) ^ 2) 2| ≤ ((139468453 : ℝ) / 50000000000000000000000000) := fun k hk => by
  have hb0 := ev_A_10_bd_0; have hb1 := ev_A_10_bd_1; simp only [Bool.and_eq_true] at hb0 hb1
  have hchk := checkEserStream_of_forall 80 64 2 36893488147419103232 0 863554413089 0 431777206545 7910 282 ev_A_10_Ep_0 ev_A_10_Em_0 ev_A_10_Ep_1 ev_A_10_Em_1 ev_A_10_Ep_2 ev_A_10_Em_2 (fun r hr => by simpa using checkEserChk_sound 256 80 64 2 36893488147419103232 0 863554413089 0 431777206545 31 0 7910 282 _ _ _ _ _ _ ev_A_10_eser_2 r (by omega) (by omega))
  have hm := eser_step_sound (p := 0) hchk ev_A_10_al ev_A_10_tb (base := fun r => 2 / Real.sqrt SG10.aR * Real.exp (-π * (1 / SG10.aR) * (((282 + r : ℤ) : ℝ) / 512) ^ 2)) (δ0 := ((288250339 : ℝ) / 10000000000000000000)) (δ1 := ((119410911 : ℝ) / 10000000000000000000000)) (M0 := (2 : ℝ) ^ 61 / 2 ^ 64 + ((288250339 : ℝ) / 10000000000000000000)) (M1 := (2 : ℝ) ^ 48 / 2 ^ 64 + ((119410911 : ℝ) / 10000000000000000000000)) ev_A_10_E_0 ev_A_10_E_1 (fun r hr => abs_exact_le_of_cb (by omega) (by norm_num) hb0.1 hb0.2 (ev_A_10_E_0 r hr)) (fun r hr => abs_exact_le_of_cb (by omega) (by norm_num) hb1.1 hb1.2 (ev_A_10_E_1 r hr)) (by positivity) (by positivity) (by positivity) (by positivity) k hk
  refine hm.trans ?_
  have hkR : (k : ℝ) ≤ 7909 := by exact_mod_cast (by omega : k ≤ 7909)
  simp only [Int.cast_add, Int.cast_ofNat, Int.cast_natCast, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (282 : ℝ) + k)]
  norm_num; linarith only [hkR]
private lemma ft_A_10_alu : |(((3537118876014220 : ℤ) - 0 : ℤ) : ℝ) / 2 ^ 64 - (2 * π * (1 / (2 * 512)) / 32)| ≤ 16 / 2 ^ 64 := by have h := pi_mul_near (by omega : 0 < 16384) c_ft_A_10_alu; convert h using 2; ring
private lemma ft_A_10_u_snd_0 : ∀ k < 97, |(laneInt 80 ft_A_10_up_0 ft_A_10_um_0 k : ℝ) / 2 ^ 64 - SG10.cR k * (2 * π * SG10.sR k * (1 / (2 * 512))) ^ 0 / (Nat.factorial 0 : ℝ)| ≤ 0 := fun k _ => by
  simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one, ft_A_10_up_0, ft_A_10_um_0]
  rw [laneInt_shiftLeft_16 (fun r => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) g10_cp_bd r) (Nat.pow_le_pow_right (by omega) (by omega))) (fun r => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) g10_cm_bd r) (Nat.pow_le_pow_right (by omega) (by omega))), SGroup.cR]
  dsimp only [SG10]; rw [sub_self, abs_zero]
private lemma ft_A_10_T_0 : ∀ r < 8192, |(laneInt 80 ft_A_10_Tp_0 ft_A_10_Tm_0 r : ℝ) / 2 ^ 64 - (∑ k ∈ range 97, I ^ 0 * Complex.ofReal (SG10.cR k * (2 * π * SG10.sR k * (1 / (2 * 512))) ^ 0 / (Nat.factorial 0 : ℝ)) * Complex.exp (2 * π * I * (k : ℂ) * (r : ℂ) / ((16384 : ℕ) : ℂ))).re| ≤ ((891959321 : ℝ) / 10000000000000000) := by
  have hch_bd := ch16384_bd; simp only [Bool.and_eq_true] at hch_bd
  rcases hch_bd with ⟨⟨⟨hcrp_b, hcrm_b⟩, hcip_b⟩, hcim_b⟩
  have ha_c := ft_A_10_a_0; simp only [Bool.and_eq_true] at ha_c
  rcases ha_c with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hup_b, hum_b⟩, harp_b⟩, harm_b⟩, haip_b⟩, haim_b⟩, _⟩, _⟩, hmr⟩, hmi⟩
  have hmrw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 97 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 1 0 97 _ _ _ _ _ _ hmr k (by omega) (by omega))
  have hmiw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 97 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 1 0 97 _ _ _ _ _ _ hmi k (by omega) (by omega))
  have ha_s := mul_real_chirp_sound hmrw hmiw ft_A_10_u_snd_0 (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hup_b hum_b (ft_A_10_u_snd_0 k hk)) (fun k hk => ch16384_sound k (by omega)) (fun k _ => by rw [show π * I * ((k : ℂ) ^ 2) / 16384 = (((π * ((k : ℝ) ^ 2) / 16384 : ℝ) : ℂ)) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]) (by positivity) (by positivity)
  have hL1p : ∑ k ∈ range 97, |SG10.cR k * (2 * π * SG10.sR k * (1 / (2 * 512))) ^ 0 / (Nat.factorial 0 : ℝ)| ≤ ((11718976800416402 : ℝ) / 2 ^ 48) * (2 * π * (96 / 32) * (1 / (2 * 512))) ^ 0 / (Nat.factorial 0 : ℝ) := by
    calc _ ≤ ∑ k ∈ range 97, |SG10.cR k| * ((2 * π * (96 / 32) * (1 / (2 * 512))) ^ 0 / (Nat.factorial 0 : ℝ)) := Finset.sum_le_sum fun k hk => by
          have hsr0 : 0 ≤ SG10.sR k := by unfold SGroup.sR; positivity
          rw [abs_div, abs_mul, abs_pow, abs_of_nonneg (a := 2 * π * SG10.sR k * (1 / (2 * 512))) (by positivity), abs_of_pos (a := (Nat.factorial 0 : ℝ)) (Nat.cast_pos.mpr (Nat.factorial_pos 0)), mul_div_assoc]
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 0) (by positivity)) (abs_nonneg _)
          have hsk : SG10.sR k ≤ (96 : ℝ) / 32 := by simp only [SG10, SGroup.sR, Nat.zero_add]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by have := Finset.mem_range.mp hk; omega : k ≤ 96)) (by positivity)
          have : 0 ≤ π := pi_pos.le; nlinarith only [hsk, this]
      _ = (∑ k ∈ range 97, |SG10.cR k|) * _ := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right SG10_l1 (by positivity)
  have hbt := bluestein_cert_sound (K := 97) (M := 16384) (shift := 96) (lenOut := 8192) (B := 65) (tol := 680564733841876926926749214863536422912) (cs := 256) (chunks := 32) (p := 0) (by omega) (by omega) rfl (by omega) (by norm_num) (by norm_num) (by norm_num) (fun k _ => cb_lane (by omega) (by norm_num) harp_b k) (fun k _ => cb_lane (by omega) (by norm_num) harm_b k) (fun k _ => cb_lane (by omega) (by norm_num) haip_b k) (fun k _ => cb_lane (by omega) (by norm_num) haim_b k) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrp_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrm_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcip_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcim_b d) (Nat.pow_le_pow_right (by omega) (by omega))) ha_s hL1p (fun d hd => ch16384_sound d (by omega)) (fun r hr => by rw [rotChirp_mod4 0]; exact norm_rotChirp_0 (ch16384_sound r (by omega))) (by positivity) (by positivity) ft_A_10_conv_0
  intro r hr; refine (hbt r hr).trans ?_; norm_num [Nat.factorial]
private lemma ft_A_10_u_snd_1 : ∀ k < 97, |(laneInt 80 ft_A_10_up_1 ft_A_10_um_1 k : ℝ) / 2 ^ 64 - SG10.cR k * (2 * π * SG10.sR k * (1 / (2 * 512))) ^ 1 / (Nat.factorial 1 : ℝ)| ≤ ((833751471 : ℝ) / 10000000000000000000000000) := fun k hk => by
  have hap := ft_A_10_a_0; simp only [Bool.and_eq_true] at hap
  have hchk := checkEserStream_of_forall 80 64 1 36893488147419103232 3537118876014220 0 0 0 97 0 0 0 ft_A_10_up_0 ft_A_10_um_0 ft_A_10_up_1 ft_A_10_um_1 (fun r hr => by simpa using checkEserChk_sound 256 80 64 1 36893488147419103232 3537118876014220 0 0 0 1 0 97 0 0 0 _ _ _ _ ft_A_10_u_1 r (by omega) (by omega))
  have hm := mul_idx_scale_sound (by omega : 0 < 1) hchk ft_A_10_alu (u := fun r => SG10.cR r * (2 * π * SG10.sR r * (1 / (2 * 512))) ^ 0 / (Nat.factorial 0 : ℝ)) (δu := 0) (Mu := (2 : ℝ) ^ 64 / 2 ^ 64 + 0) ft_A_10_u_snd_0 (fun r hr => abs_exact_le_of_cb (by omega) (by norm_num) hap.1.1.1.1.1.1.1.1.1 hap.1.1.1.1.1.1.1.1.2 (ft_A_10_u_snd_0 r hr)) (by positivity) (by positivity) k hk
  rw [show SG10.cR k * (2 * π * SG10.sR k * (1 / (2 * 512))) ^ 1 / (Nat.factorial 1 : ℝ) = ((0 + (k : ℤ) : ℤ) : ℝ) * (2 * π * (1 / (2 * 512)) / 32) * (SG10.cR k * (2 * π * SG10.sR k * (1 / (2 * 512))) ^ 0 / (Nat.factorial 0 : ℝ)) / (1 : ℕ) by simp only [SG10, SGroup.sR, Nat.zero_add, Nat.factorial_succ, pow_succ]; push_cast; ring]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
  have hkR : (k : ℝ) ≤ 96 := by exact_mod_cast (by omega : k ≤ 96)
  norm_num; linarith only [hkR]
private lemma ft_A_10_T_1 : ∀ r < 8192, |(laneInt 80 ft_A_10_Tp_1 ft_A_10_Tm_1 r : ℝ) / 2 ^ 64 - (∑ k ∈ range 97, I ^ 1 * Complex.ofReal (SG10.cR k * (2 * π * SG10.sR k * (1 / (2 * 512))) ^ 1 / (Nat.factorial 1 : ℝ)) * Complex.exp (2 * π * I * (k : ℂ) * (r : ℂ) / ((16384 : ℕ) : ℂ))).re| ≤ ((225827109 : ℝ) / 100000000000000000) := by
  have hch_bd := ch16384_bd; simp only [Bool.and_eq_true] at hch_bd
  rcases hch_bd with ⟨⟨⟨hcrp_b, hcrm_b⟩, hcip_b⟩, hcim_b⟩
  have ha_c := ft_A_10_a_1; simp only [Bool.and_eq_true] at ha_c
  rcases ha_c with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hup_b, hum_b⟩, harp_b⟩, harm_b⟩, haip_b⟩, haim_b⟩, _⟩, _⟩, hmr⟩, hmi⟩
  have hmrw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 97 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 1 0 97 _ _ _ _ _ _ hmr k (by omega) (by omega))
  have hmiw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 97 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 1 0 97 _ _ _ _ _ _ hmi k (by omega) (by omega))
  have ha_s := mul_real_chirp_sound hmrw hmiw ft_A_10_u_snd_1 (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hup_b hum_b (ft_A_10_u_snd_1 k hk)) (fun k hk => ch16384_sound k (by omega)) (fun k _ => by rw [show π * I * ((k : ℂ) ^ 2) / 16384 = (((π * ((k : ℝ) ^ 2) / 16384 : ℝ) : ℂ)) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]) (by positivity) (by positivity)
  have hL1p : ∑ k ∈ range 97, |SG10.cR k * (2 * π * SG10.sR k * (1 / (2 * 512))) ^ 1 / (Nat.factorial 1 : ℝ)| ≤ ((11718976800416402 : ℝ) / 2 ^ 48) * (2 * π * (96 / 32) * (1 / (2 * 512))) ^ 1 / (Nat.factorial 1 : ℝ) := by
    calc _ ≤ ∑ k ∈ range 97, |SG10.cR k| * ((2 * π * (96 / 32) * (1 / (2 * 512))) ^ 1 / (Nat.factorial 1 : ℝ)) := Finset.sum_le_sum fun k hk => by
          have hsr0 : 0 ≤ SG10.sR k := by unfold SGroup.sR; positivity
          rw [abs_div, abs_mul, abs_pow, abs_of_nonneg (a := 2 * π * SG10.sR k * (1 / (2 * 512))) (by positivity), abs_of_pos (a := (Nat.factorial 1 : ℝ)) (Nat.cast_pos.mpr (Nat.factorial_pos 1)), mul_div_assoc]
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 1) (by positivity)) (abs_nonneg _)
          have hsk : SG10.sR k ≤ (96 : ℝ) / 32 := by simp only [SG10, SGroup.sR, Nat.zero_add]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by have := Finset.mem_range.mp hk; omega : k ≤ 96)) (by positivity)
          have : 0 ≤ π := pi_pos.le; nlinarith only [hsk, this]
      _ = (∑ k ∈ range 97, |SG10.cR k|) * _ := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right SG10_l1 (by positivity)
  have hbt := bluestein_cert_sound (K := 97) (M := 16384) (shift := 96) (lenOut := 8192) (B := 65) (tol := 680564733841876926926749214863536422912) (cs := 256) (chunks := 32) (p := 1) (by omega) (by omega) rfl (by omega) (by norm_num) (by norm_num) (by norm_num) (fun k _ => cb_lane (by omega) (by norm_num) harp_b k) (fun k _ => cb_lane (by omega) (by norm_num) harm_b k) (fun k _ => cb_lane (by omega) (by norm_num) haip_b k) (fun k _ => cb_lane (by omega) (by norm_num) haim_b k) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrp_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrm_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcip_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcim_b d) (Nat.pow_le_pow_right (by omega) (by omega))) ha_s hL1p (fun d hd => ch16384_sound d (by omega)) (fun r hr => by rw [rotChirp_mod4 1]; exact norm_rotChirp_1 (ch16384_sound r (by omega))) (by positivity) (by positivity) ft_A_10_conv_1
  have hpi := pi_bounds
  have hpow : (2 * π * (96 / 32) * (1 / (2 * 512))) ^ 1 ≤ (2 * (3141593 / 1000000) * (96 / 32) * (1 / (2 * 512))) ^ 1 := pow_le_pow_left₀ (by positivity) (by linarith only [hpi.2]) 1
  intro r hr; refine (hbt r hr).trans ?_
  norm_num [Nat.factorial] at hpow ⊢; linarith only [hpow]
private lemma ft_A_10_u_snd_2 : ∀ k < 97, |(laneInt 80 ft_A_10_up_2 ft_A_10_um_2 k : ℝ) / 2 ^ 64 - SG10.cR k * (2 * π * SG10.sR k * (1 / (2 * 512))) ^ 2 / (Nat.factorial 2 : ℝ)| ≤ ((53065699 : ℝ) / 25000000000000000000000000) := fun k hk => by
  have hap := ft_A_10_a_1; simp only [Bool.and_eq_true] at hap
  have hchk := checkEserStream_of_forall 80 64 2 36893488147419103232 3537118876014220 0 0 0 97 0 0 0 ft_A_10_up_1 ft_A_10_um_1 ft_A_10_up_2 ft_A_10_um_2 (fun r hr => by simpa using checkEserChk_sound 256 80 64 2 36893488147419103232 3537118876014220 0 0 0 1 0 97 0 0 0 _ _ _ _ ft_A_10_u_2 r (by omega) (by omega))
  have hm := mul_idx_scale_sound (by omega : 0 < 2) hchk ft_A_10_alu (u := fun r => SG10.cR r * (2 * π * SG10.sR r * (1 / (2 * 512))) ^ 1 / (Nat.factorial 1 : ℝ)) (δu := ((833751471 : ℝ) / 10000000000000000000000000)) (Mu := (2 : ℝ) ^ 59 / 2 ^ 64 + ((833751471 : ℝ) / 10000000000000000000000000)) ft_A_10_u_snd_1 (fun r hr => abs_exact_le_of_cb (by omega) (by norm_num) hap.1.1.1.1.1.1.1.1.1 hap.1.1.1.1.1.1.1.1.2 (ft_A_10_u_snd_1 r hr)) (by positivity) (by positivity) k hk
  rw [show SG10.cR k * (2 * π * SG10.sR k * (1 / (2 * 512))) ^ 2 / (Nat.factorial 2 : ℝ) = ((0 + (k : ℤ) : ℤ) : ℝ) * (2 * π * (1 / (2 * 512)) / 32) * (SG10.cR k * (2 * π * SG10.sR k * (1 / (2 * 512))) ^ 1 / (Nat.factorial 1 : ℝ)) / (2 : ℕ) by simp only [SG10, SGroup.sR, Nat.zero_add, Nat.factorial_succ, pow_succ]; push_cast; ring]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
  have hkR : (k : ℝ) ≤ 96 := by exact_mod_cast (by omega : k ≤ 96)
  norm_num; linarith only [hkR]
private lemma ft_A_10_T_2 : ∀ r < 8192, |(laneInt 80 ft_A_10_Tp_2 ft_A_10_Tm_2 r : ℝ) / 2 ^ 64 - (∑ k ∈ range 97, I ^ 2 * Complex.ofReal (SG10.cR k * (2 * π * SG10.sR k * (1 / (2 * 512))) ^ 2 / (Nat.factorial 2 : ℝ)) * Complex.exp (2 * π * I * (k : ℂ) * (r : ℂ) / ((16384 : ℕ) : ℂ))).re| ≤ ((186981539 : ℝ) / 10000000000000000000) := by
  have hch_bd := ch16384_bd; simp only [Bool.and_eq_true] at hch_bd
  rcases hch_bd with ⟨⟨⟨hcrp_b, hcrm_b⟩, hcip_b⟩, hcim_b⟩
  have ha_c := ft_A_10_a_2; simp only [Bool.and_eq_true] at ha_c
  rcases ha_c with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hup_b, hum_b⟩, harp_b⟩, harm_b⟩, haip_b⟩, haim_b⟩, _⟩, _⟩, hmr⟩, hmi⟩
  have hmrw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 97 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 1 0 97 _ _ _ _ _ _ hmr k (by omega) (by omega))
  have hmiw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 97 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 1 0 97 _ _ _ _ _ _ hmi k (by omega) (by omega))
  have ha_s := mul_real_chirp_sound hmrw hmiw ft_A_10_u_snd_2 (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hup_b hum_b (ft_A_10_u_snd_2 k hk)) (fun k hk => ch16384_sound k (by omega)) (fun k _ => by rw [show π * I * ((k : ℂ) ^ 2) / 16384 = (((π * ((k : ℝ) ^ 2) / 16384 : ℝ) : ℂ)) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]) (by positivity) (by positivity)
  have hL1p : ∑ k ∈ range 97, |SG10.cR k * (2 * π * SG10.sR k * (1 / (2 * 512))) ^ 2 / (Nat.factorial 2 : ℝ)| ≤ ((11718976800416402 : ℝ) / 2 ^ 48) * (2 * π * (96 / 32) * (1 / (2 * 512))) ^ 2 / (Nat.factorial 2 : ℝ) := by
    calc _ ≤ ∑ k ∈ range 97, |SG10.cR k| * ((2 * π * (96 / 32) * (1 / (2 * 512))) ^ 2 / (Nat.factorial 2 : ℝ)) := Finset.sum_le_sum fun k hk => by
          have hsr0 : 0 ≤ SG10.sR k := by unfold SGroup.sR; positivity
          rw [abs_div, abs_mul, abs_pow, abs_of_nonneg (a := 2 * π * SG10.sR k * (1 / (2 * 512))) (by positivity), abs_of_pos (a := (Nat.factorial 2 : ℝ)) (Nat.cast_pos.mpr (Nat.factorial_pos 2)), mul_div_assoc]
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 2) (by positivity)) (abs_nonneg _)
          have hsk : SG10.sR k ≤ (96 : ℝ) / 32 := by simp only [SG10, SGroup.sR, Nat.zero_add]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by have := Finset.mem_range.mp hk; omega : k ≤ 96)) (by positivity)
          have : 0 ≤ π := pi_pos.le; nlinarith only [hsk, this]
      _ = (∑ k ∈ range 97, |SG10.cR k|) * _ := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right SG10_l1 (by positivity)
  have hbt := bluestein_cert_sound (K := 97) (M := 16384) (shift := 96) (lenOut := 8192) (B := 65) (tol := 680564733841876926926749214863536422912) (cs := 256) (chunks := 32) (p := 2) (by omega) (by omega) rfl (by omega) (by norm_num) (by norm_num) (by norm_num) (fun k _ => cb_lane (by omega) (by norm_num) harp_b k) (fun k _ => cb_lane (by omega) (by norm_num) harm_b k) (fun k _ => cb_lane (by omega) (by norm_num) haip_b k) (fun k _ => cb_lane (by omega) (by norm_num) haim_b k) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrp_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrm_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcip_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcim_b d) (Nat.pow_le_pow_right (by omega) (by omega))) ha_s hL1p (fun d hd => ch16384_sound d (by omega)) (fun r hr => by rw [rotChirp_mod4 2]; exact norm_rotChirp_2 (ch16384_sound r (by omega))) (by positivity) (by positivity) ft_A_10_conv_2
  have hpi := pi_bounds
  have hpow : (2 * π * (96 / 32) * (1 / (2 * 512))) ^ 2 ≤ (2 * (3141593 / 1000000) * (96 / 32) * (1 / (2 * 512))) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith only [hpi.2]) 2
  intro r hr; refine (hbt r hr).trans ?_
  norm_num [Nat.factorial] at hpow ⊢; linarith only [hpow]
private lemma ft_A_10_u_snd_3 : ∀ k < 97, |(laneInt 80 ft_A_10_up_3 ft_A_10_um_3 k : ℝ) / 2 ^ 64 - SG10.cR k * (2 * π * SG10.sR k * (1 / (2 * 512))) ^ 3 / (Nat.factorial 3 : ℝ)| ≤ ((740106543 : ℝ) / 10000000000000000000000000000) := fun k hk => by
  have hap := ft_A_10_a_2; simp only [Bool.and_eq_true] at hap
  have hchk := checkEserStream_of_forall 80 64 3 55340232221128654848 3537118876014220 0 0 0 97 0 0 0 ft_A_10_up_2 ft_A_10_um_2 ft_A_10_up_3 ft_A_10_um_3 (fun r hr => by simpa using checkEserChk_sound 256 80 64 3 55340232221128654848 3537118876014220 0 0 0 1 0 97 0 0 0 _ _ _ _ ft_A_10_u_3 r (by omega) (by omega))
  have hm := mul_idx_scale_sound (by omega : 0 < 3) hchk ft_A_10_alu (u := fun r => SG10.cR r * (2 * π * SG10.sR r * (1 / (2 * 512))) ^ 2 / (Nat.factorial 2 : ℝ)) (δu := ((53065699 : ℝ) / 25000000000000000000000000)) (Mu := (2 : ℝ) ^ 52 / 2 ^ 64 + ((53065699 : ℝ) / 25000000000000000000000000)) ft_A_10_u_snd_2 (fun r hr => abs_exact_le_of_cb (by omega) (by norm_num) hap.1.1.1.1.1.1.1.1.1 hap.1.1.1.1.1.1.1.1.2 (ft_A_10_u_snd_2 r hr)) (by positivity) (by positivity) k hk
  rw [show SG10.cR k * (2 * π * SG10.sR k * (1 / (2 * 512))) ^ 3 / (Nat.factorial 3 : ℝ) = ((0 + (k : ℤ) : ℤ) : ℝ) * (2 * π * (1 / (2 * 512)) / 32) * (SG10.cR k * (2 * π * SG10.sR k * (1 / (2 * 512))) ^ 2 / (Nat.factorial 2 : ℝ)) / (3 : ℕ) by simp only [SG10, SGroup.sR, Nat.zero_add, Nat.factorial_succ, pow_succ]; push_cast; ring]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
  have hkR : (k : ℝ) ≤ 96 := by exact_mod_cast (by omega : k ≤ 96)
  norm_num; linarith only [hkR]
private lemma ft_A_10_T_3 : ∀ r < 8192, |(laneInt 80 ft_A_10_Tp_3 ft_A_10_Tm_3 r : ℝ) / 2 ^ 64 - (∑ k ∈ range 97, I ^ 3 * Complex.ofReal (SG10.cR k * (2 * π * SG10.sR k * (1 / (2 * 512))) ^ 3 / (Nat.factorial 3 : ℝ)) * Complex.exp (2 * π * I * (k : ℂ) * (r : ℂ) / ((16384 : ℕ) : ℂ))).re| ≤ ((134402767 : ℝ) / 1000000000000000000000) := by
  have hch_bd := ch16384_bd; simp only [Bool.and_eq_true] at hch_bd
  rcases hch_bd with ⟨⟨⟨hcrp_b, hcrm_b⟩, hcip_b⟩, hcim_b⟩
  have ha_c := ft_A_10_a_3; simp only [Bool.and_eq_true] at ha_c
  rcases ha_c with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hup_b, hum_b⟩, harp_b⟩, harm_b⟩, haip_b⟩, haim_b⟩, _⟩, _⟩, hmr⟩, hmi⟩
  have hmrw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 97 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 1 0 97 _ _ _ _ _ _ hmr k (by omega) (by omega))
  have hmiw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 97 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 1 0 97 _ _ _ _ _ _ hmi k (by omega) (by omega))
  have ha_s := mul_real_chirp_sound hmrw hmiw ft_A_10_u_snd_3 (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hup_b hum_b (ft_A_10_u_snd_3 k hk)) (fun k hk => ch16384_sound k (by omega)) (fun k _ => by rw [show π * I * ((k : ℂ) ^ 2) / 16384 = (((π * ((k : ℝ) ^ 2) / 16384 : ℝ) : ℂ)) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]) (by positivity) (by positivity)
  have hL1p : ∑ k ∈ range 97, |SG10.cR k * (2 * π * SG10.sR k * (1 / (2 * 512))) ^ 3 / (Nat.factorial 3 : ℝ)| ≤ ((11718976800416402 : ℝ) / 2 ^ 48) * (2 * π * (96 / 32) * (1 / (2 * 512))) ^ 3 / (Nat.factorial 3 : ℝ) := by
    calc _ ≤ ∑ k ∈ range 97, |SG10.cR k| * ((2 * π * (96 / 32) * (1 / (2 * 512))) ^ 3 / (Nat.factorial 3 : ℝ)) := Finset.sum_le_sum fun k hk => by
          have hsr0 : 0 ≤ SG10.sR k := by unfold SGroup.sR; positivity
          rw [abs_div, abs_mul, abs_pow, abs_of_nonneg (a := 2 * π * SG10.sR k * (1 / (2 * 512))) (by positivity), abs_of_pos (a := (Nat.factorial 3 : ℝ)) (Nat.cast_pos.mpr (Nat.factorial_pos 3)), mul_div_assoc]
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 3) (by positivity)) (abs_nonneg _)
          have hsk : SG10.sR k ≤ (96 : ℝ) / 32 := by simp only [SG10, SGroup.sR, Nat.zero_add]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by have := Finset.mem_range.mp hk; omega : k ≤ 96)) (by positivity)
          have : 0 ≤ π := pi_pos.le; nlinarith only [hsk, this]
      _ = (∑ k ∈ range 97, |SG10.cR k|) * _ := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right SG10_l1 (by positivity)
  have hbt := bluestein_cert_sound (K := 97) (M := 16384) (shift := 96) (lenOut := 8192) (B := 65) (tol := 680564733841876926926749214863536422912) (cs := 256) (chunks := 32) (p := 3) (by omega) (by omega) rfl (by omega) (by norm_num) (by norm_num) (by norm_num) (fun k _ => cb_lane (by omega) (by norm_num) harp_b k) (fun k _ => cb_lane (by omega) (by norm_num) harm_b k) (fun k _ => cb_lane (by omega) (by norm_num) haip_b k) (fun k _ => cb_lane (by omega) (by norm_num) haim_b k) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrp_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrm_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcip_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcim_b d) (Nat.pow_le_pow_right (by omega) (by omega))) ha_s hL1p (fun d hd => ch16384_sound d (by omega)) (fun r hr => by rw [rotChirp_mod4 3]; exact norm_rotChirp_3 (ch16384_sound r (by omega))) (by positivity) (by positivity) ft_A_10_conv_3
  have hpi := pi_bounds
  have hpow : (2 * π * (96 / 32) * (1 / (2 * 512))) ^ 3 ≤ (2 * (3141593 / 1000000) * (96 / 32) * (1 / (2 * 512))) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith only [hpi.2]) 3
  intro r hr; refine (hbt r hr).trans ?_
  norm_num [Nat.factorial] at hpow ⊢; linarith only [hpow]
private lemma ft_A_10_u_snd_4 : ∀ k < 97, |(laneInt 80 ft_A_10_up_4 ft_A_10_um_4 k : ℝ) / 2 ^ 64 - SG10.cR k * (2 * π * SG10.sR k * (1 / (2 * 512))) ^ 4 / (Nat.factorial 4 : ℝ)| ≤ ((41037879 : ℝ) / 1000000000000000000000000000) := fun k hk => by
  have hap := ft_A_10_a_3; simp only [Bool.and_eq_true] at hap
  have hchk := checkEserStream_of_forall 80 64 4 55340232221128654848 3537118876014220 0 0 0 97 0 0 0 ft_A_10_up_3 ft_A_10_um_3 ft_A_10_up_4 ft_A_10_um_4 (fun r hr => by simpa using checkEserChk_sound 256 80 64 4 55340232221128654848 3537118876014220 0 0 0 1 0 97 0 0 0 _ _ _ _ ft_A_10_u_4 r (by omega) (by omega))
  have hm := mul_idx_scale_sound (by omega : 0 < 4) hchk ft_A_10_alu (u := fun r => SG10.cR r * (2 * π * SG10.sR r * (1 / (2 * 512))) ^ 3 / (Nat.factorial 3 : ℝ)) (δu := ((740106543 : ℝ) / 10000000000000000000000000000)) (Mu := (2 : ℝ) ^ 45 / 2 ^ 64 + ((740106543 : ℝ) / 10000000000000000000000000000)) ft_A_10_u_snd_3 (fun r hr => abs_exact_le_of_cb (by omega) (by norm_num) hap.1.1.1.1.1.1.1.1.1 hap.1.1.1.1.1.1.1.1.2 (ft_A_10_u_snd_3 r hr)) (by positivity) (by positivity) k hk
  rw [show SG10.cR k * (2 * π * SG10.sR k * (1 / (2 * 512))) ^ 4 / (Nat.factorial 4 : ℝ) = ((0 + (k : ℤ) : ℤ) : ℝ) * (2 * π * (1 / (2 * 512)) / 32) * (SG10.cR k * (2 * π * SG10.sR k * (1 / (2 * 512))) ^ 3 / (Nat.factorial 3 : ℝ)) / (4 : ℕ) by simp only [SG10, SGroup.sR, Nat.zero_add, Nat.factorial_succ, pow_succ]; push_cast; ring]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
  have hkR : (k : ℝ) ≤ 96 := by exact_mod_cast (by omega : k ≤ 96)
  norm_num; linarith only [hkR]
private lemma ft_A_10_T_4 : ∀ r < 8192, |(laneInt 80 ft_A_10_Tp_4 ft_A_10_Tm_4 r : ℝ) / 2 ^ 64 - (∑ k ∈ range 97, I ^ 4 * Complex.ofReal (SG10.cR k * (2 * π * SG10.sR k * (1 / (2 * 512))) ^ 4 / (Nat.factorial 4 : ℝ)) * Complex.exp (2 * π * I * (k : ℂ) * (r : ℂ) / ((16384 : ℕ) : ℂ))).re| ≤ ((579819993 : ℝ) / 1000000000000000000000000) := by
  have hch_bd := ch16384_bd; simp only [Bool.and_eq_true] at hch_bd
  rcases hch_bd with ⟨⟨⟨hcrp_b, hcrm_b⟩, hcip_b⟩, hcim_b⟩
  have ha_c := ft_A_10_a_4; simp only [Bool.and_eq_true] at ha_c
  rcases ha_c with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hup_b, hum_b⟩, harp_b⟩, harm_b⟩, haip_b⟩, haim_b⟩, _⟩, _⟩, hmr⟩, hmi⟩
  have hmrw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 97 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 1 0 97 _ _ _ _ _ _ hmr k (by omega) (by omega))
  have hmiw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 97 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 1 0 97 _ _ _ _ _ _ hmi k (by omega) (by omega))
  have ha_s := mul_real_chirp_sound hmrw hmiw ft_A_10_u_snd_4 (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hup_b hum_b (ft_A_10_u_snd_4 k hk)) (fun k hk => ch16384_sound k (by omega)) (fun k _ => by rw [show π * I * ((k : ℂ) ^ 2) / 16384 = (((π * ((k : ℝ) ^ 2) / 16384 : ℝ) : ℂ)) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]) (by positivity) (by positivity)
  have hL1p : ∑ k ∈ range 97, |SG10.cR k * (2 * π * SG10.sR k * (1 / (2 * 512))) ^ 4 / (Nat.factorial 4 : ℝ)| ≤ ((11718976800416402 : ℝ) / 2 ^ 48) * (2 * π * (96 / 32) * (1 / (2 * 512))) ^ 4 / (Nat.factorial 4 : ℝ) := by
    calc _ ≤ ∑ k ∈ range 97, |SG10.cR k| * ((2 * π * (96 / 32) * (1 / (2 * 512))) ^ 4 / (Nat.factorial 4 : ℝ)) := Finset.sum_le_sum fun k hk => by
          have hsr0 : 0 ≤ SG10.sR k := by unfold SGroup.sR; positivity
          rw [abs_div, abs_mul, abs_pow, abs_of_nonneg (a := 2 * π * SG10.sR k * (1 / (2 * 512))) (by positivity), abs_of_pos (a := (Nat.factorial 4 : ℝ)) (Nat.cast_pos.mpr (Nat.factorial_pos 4)), mul_div_assoc]
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 4) (by positivity)) (abs_nonneg _)
          have hsk : SG10.sR k ≤ (96 : ℝ) / 32 := by simp only [SG10, SGroup.sR, Nat.zero_add]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by have := Finset.mem_range.mp hk; omega : k ≤ 96)) (by positivity)
          have : 0 ≤ π := pi_pos.le; nlinarith only [hsk, this]
      _ = (∑ k ∈ range 97, |SG10.cR k|) * _ := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right SG10_l1 (by positivity)
  have hbt := bluestein_cert_sound (K := 97) (M := 16384) (shift := 96) (lenOut := 8192) (B := 65) (tol := 680564733841876926926749214863536422912) (cs := 256) (chunks := 32) (p := 4) (by omega) (by omega) rfl (by omega) (by norm_num) (by norm_num) (by norm_num) (fun k _ => cb_lane (by omega) (by norm_num) harp_b k) (fun k _ => cb_lane (by omega) (by norm_num) harm_b k) (fun k _ => cb_lane (by omega) (by norm_num) haip_b k) (fun k _ => cb_lane (by omega) (by norm_num) haim_b k) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrp_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrm_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcip_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcim_b d) (Nat.pow_le_pow_right (by omega) (by omega))) ha_s hL1p (fun d hd => ch16384_sound d (by omega)) (fun r hr => by rw [rotChirp_mod4 4]; exact norm_rotChirp_0 (ch16384_sound r (by omega))) (by positivity) (by positivity) ft_A_10_conv_4
  have hpi := pi_bounds
  have hpow : (2 * π * (96 / 32) * (1 / (2 * 512))) ^ 4 ≤ (2 * (3141593 / 1000000) * (96 / 32) * (1 / (2 * 512))) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith only [hpi.2]) 4
  intro r hr; refine (hbt r hr).trans ?_
  norm_num [Nat.factorial] at hpow ⊢; linarith only [hpow]
theorem ft_A_10_sound {j : ℕ} (hj1 : 282 ≤ j) (hj2 : j < 8192) {u : ℝ} (hu : |u| ≤ 1) :
    |SG10.fourier ((j : ℝ) / 512 + u / (2 * 512)) -
      ∑ i ∈ range (14 + 1), (∑ q ∈ range (i + 1),
        (if q < 3 then (laneInt 80 (ev_A_10_EpFn q) (ev_A_10_EmFn q) (j - 282) : ℝ) / 2 ^ 64 else 0) *
        (if i - q < 5 then (laneInt 80 (ft_A_10_TpFn (i - q)) (ft_A_10_TmFn (i - q)) (j % 16384) : ℝ) / 2 ^ 64 else 0)) * u ^ i| ≤ ((1280054337 : ℝ) / 100000000000000000) := by
  have hpi := pi_bounds; have ha0 : 0 < SG10.aR := by norm_num [SG10, SGroup.aR]
  have henv := env_taylor_sound (a := SG10.aR) (η := 1 / (2 * 512)) (A := ((47939 : ℝ) / 125000000)) (B := ((117047 : ℝ) / 10000000000000)) (ylo := ((563 : ℝ) / 1024)) (y0 := (j : ℝ) / 512) (mE := 2) (Ep := ev_A_10_EpFn) (Em := ev_A_10_EmFn) (δE := fun q => match q with | 0 => ((288250339 : ℝ) / 10000000000000000000) | 1 => ((119410911 : ℝ) / 10000000000000000000000) | 2 => ((139468453 : ℝ) / 50000000000000000000000000) | _ => 0) ha0 (by positivity) (by norm_num) (by (have hjR : (282 : ℝ) ≤ j := by exact_mod_cast hj1); linarith only [hjR]) (fun x hx => by (have hjR : (j : ℝ) ≤ 8191 := by exact_mod_cast (by omega : j ≤ 8191)); (have hx0 : 0 ≤ x := by (have hj0R : (282 : ℝ) ≤ j := by exact_mod_cast hj1); linarith only [hx.1, hj0R]); (have hxb : x ≤ (8191 : ℝ) / 512 + 1 / (2 * 512) := by linarith only [hx.2, hjR]); rw [abs_of_nonneg (by positivity)]; simp only [SG10, SGroup.aR]; push_cast; nlinarith only [hxb, hx0, hpi.2, pi_pos]) (by simp only [SG10, SGroup.aR]; push_cast; linarith only [hpi.2]) (j - 282) (fun q hq => by match q with | 0 => rw [env_eq_base SG10.aR 512 282 (j - 282) j 0 (by omega)]; exact ev_A_10_E_0 (j - 282) (by omega) | 1 => rw [env_eq_base SG10.aR 512 282 (j - 282) j 1 (by omega)]; exact ev_A_10_E_1 (j - 282) (by omega) | 2 => rw [env_eq_base SG10.aR 512 282 (j - 282) j 2 (by omega)]; exact ev_A_10_E_2 (j - 282) (by omega) | _ + 3 => omega) hu
  have hecE : ecoef ((47939 : ℝ) / 125000000) ((117047 : ℝ) / 10000000000000) (2 + 1) ≤ ((2778029 : ℝ) / 200000000000000000) := by simpa using ecoef_le_of_rat ((47939 : ℚ) / 125000000) ((117047 : ℚ) / 10000000000000) ((2778029 : ℚ) / 200000000000000000) (2 + 1) (by decide +kernel)
  have hey : Real.exp (-π * (((563 : ℝ) / 1024)) ^ 2 / SG10.aR) ≤ ((25157 : ℝ) / 25000) := by
    have h := exp_pi_le (by omega : 0 < 268435456) (by positivity : 0 < 25000) c_ev_A_10_eylo; push_cast at h
    rw [show -π * (((563 : ℝ) / 1024)) ^ 2 / SG10.aR = π * ((((-316969) : ℝ) / 268435456)) by simp [SG10, SGroup.aR]; ring]; exact h
  have htrig := group_fourier_taylor (G := SG10) (Q := 512) (M := 16384) (mT := 4) (η := 1 / (2 * 512)) (smax := 96 / 32) (Tp := ft_A_10_TpFn) (Tm := ft_A_10_TmFn) (δT := fun p => match p with | 0 => ((891959321 : ℝ) / 10000000000000000) | 1 => ((225827109 : ℝ) / 100000000000000000) | 2 => ((186981539 : ℝ) / 10000000000000000000) | 3 => ((134402767 : ℝ) / 1000000000000000000000) | 4 => ((579819993 : ℝ) / 1000000000000000000000000) | _ => 0) rfl (by omega) (by norm_num [SG10]) (by norm_num [SG10]) (by positivity) (by norm_num) SG10_l1 (fun k hk => by simp only [SG10, SGroup.sR, Nat.zero_add]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by (dsimp [SG10] at hk); omega : k ≤ 96)) (by positivity)) j (fun p hp => by (have hmod : j % 16384 < 8192 := by rw [Nat.mod_eq_of_lt (by omega : j < 16384)]; omega); match p with | 0 => exact ft_A_10_T_0 (j % 16384) hmod | 1 => exact ft_A_10_T_1 (j % 16384) hmod | 2 => exact ft_A_10_T_2 (j % 16384) hmod | 3 => exact ft_A_10_T_3 (j % 16384) hmod | 4 => exact ft_A_10_T_4 (j % 16384) hmod | _ + 5 => omega) hu
  have hfg := fourier_group_prod_err (G := SG10) (m := 14) (mE := 2) (mT := 4) (Q := 512) (M := 16384) (j := j) (t := j - 282) (η := 1 / (2 * 512)) (Emax := ∑ q ∈ range (2 + 1), (fun q => match q with | 0 => (2 : ℝ) ^ 61 / 2 ^ 64 | 1 => (2 : ℝ) ^ 48 / 2 ^ 64 | 2 => (2 : ℝ) ^ 35 / 2 ^ 64 | _ => 0) q) (Ebd := fun q => match q with | 0 => (2 : ℝ) ^ 61 / 2 ^ 64 | 1 => (2 : ℝ) ^ 48 / 2 ^ 64 | 2 => (2 : ℝ) ^ 35 / 2 ^ 64 | _ => 0) (Tbd := fun r => match r with | 0 => (2 : ℝ) ^ 68 / 2 ^ 64 | 1 => (2 : ℝ) ^ 62 / 2 ^ 64 | 2 => (2 : ℝ) ^ 55 / 2 ^ 64 | 3 => (2 : ℝ) ^ 47 / 2 ^ 64 | 4 => (2 : ℝ) ^ 39 / 2 ^ 64 | _ => 0) hu ((abs_nonneg _).trans henv) ((abs_nonneg _).trans htrig) (by simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]; norm_num) SG10_l1 henv htrig (fun q hq => by match q with | 0 => have hb := ev_A_10_bd_0; simp only [Bool.and_eq_true] at hb; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]; exact div_le_div_of_nonneg_right (cb_laneInt_abs (by omega) (by norm_num) hb.1 hb.2 _) (by positivity) | 1 => have hb := ev_A_10_bd_1; simp only [Bool.and_eq_true] at hb; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]; exact div_le_div_of_nonneg_right (cb_laneInt_abs (by omega) (by norm_num) hb.1 hb.2 _) (by positivity) | 2 => have hb := ev_A_10_bd_2; simp only [Bool.and_eq_true] at hb; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]; exact div_le_div_of_nonneg_right (cb_laneInt_abs (by omega) (by norm_num) hb.1 hb.2 _) (by positivity) | _ + 3 => omega) (fun r hr => by match r with | 0 => have hb := ft_A_10_a_0; simp only [Bool.and_eq_true] at hb; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]; exact div_le_div_of_nonneg_right (cb_laneInt_abs (by omega) (by norm_num) hb.1.1.1.2 hb.1.1.2 _) (by positivity) | 1 => have hb := ft_A_10_a_1; simp only [Bool.and_eq_true] at hb; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]; exact div_le_div_of_nonneg_right (cb_laneInt_abs (by omega) (by norm_num) hb.1.1.1.2 hb.1.1.2 _) (by positivity) | 2 => have hb := ft_A_10_a_2; simp only [Bool.and_eq_true] at hb; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]; exact div_le_div_of_nonneg_right (cb_laneInt_abs (by omega) (by norm_num) hb.1.1.1.2 hb.1.1.2 _) (by positivity) | 3 => have hb := ft_A_10_a_3; simp only [Bool.and_eq_true] at hb; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]; exact div_le_div_of_nonneg_right (cb_laneInt_abs (by omega) (by norm_num) hb.1.1.1.2 hb.1.1.2 _) (by positivity) | 4 => have hb := ft_A_10_a_4; simp only [Bool.and_eq_true] at hb; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]; exact div_le_div_of_nonneg_right (cb_laneInt_abs (by omega) (by norm_num) hb.1.1.1.2 hb.1.1.2 _) (by positivity) | _ + 5 => omega) le_rfl
  rw [show u / (2 * (512 : ℝ)) = 1 / (2 * 512) * u by ring]
  refine hfg.trans ?_
  have hpowT : (2 * π * (96 / 32) * (1 / (2 * 512))) ^ (4 + 1) ≤ (2 * (3141593 / 1000000) * (96 / 32) * (1 / (2 * 512))) ^ (4 + 1) := pow_le_pow_left₀ (by positivity) (by linarith only [hpi.2]) (4 + 1)
  have hsq_le : 2 / Real.sqrt SG10.aR ≤ (2305843009213693952 + 1 : ℝ) / 2 ^ 64 := by linarith only [(abs_le.mp isq_10_near).1]
  have hprod1 : 2 / Real.sqrt SG10.aR * Real.exp (-π * (((563 : ℝ) / 1024)) ^ 2 / SG10.aR) ≤ ((2305843009213693952 + 1 : ℝ) / 2 ^ 64) * ((25157 : ℝ) / 25000) := mul_le_mul hsq_le hey (Real.exp_nonneg _) (by positivity)
  have hprod2 : 2 / Real.sqrt SG10.aR * Real.exp (-π * (((563 : ℝ) / 1024)) ^ 2 / SG10.aR) * ecoef ((47939 : ℝ) / 125000000) ((117047 : ℝ) / 10000000000000) (2 + 1) ≤ ((2305843009213693952 + 1 : ℝ) / 2 ^ 64) * ((25157 : ℝ) / 25000) * ((2778029 : ℝ) / 200000000000000000) := mul_le_mul hprod1 hecE (ecoef_nonneg (by norm_num) (by norm_num) (2 + 1)) (by positivity)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [Nat.factorial] at hpowT hprod2 ⊢; linarith only [hpowT, hprod2]

noncomputable def ev_A_11_EpFn : ℕ → ℕ | 0 => ev_A_11_Ep_0 | 1 => ev_A_11_Ep_1 | 2 => ev_A_11_Ep_2 | _ => 0
noncomputable def ev_A_11_EmFn : ℕ → ℕ | 0 => ev_A_11_Em_0 | 1 => ev_A_11_Em_1 | 2 => ev_A_11_Em_2 | _ => 0
noncomputable def ft_A_11_TpFn : ℕ → ℕ | 0 => ft_A_11_Tp_0 | 1 => ft_A_11_Tp_1 | 2 => ft_A_11_Tp_2 | 3 => ft_A_11_Tp_3 | _ => 0
noncomputable def ft_A_11_TmFn : ℕ → ℕ | 0 => ft_A_11_Tm_0 | 1 => ft_A_11_Tm_1 | 2 => ft_A_11_Tm_2 | 3 => ft_A_11_Tm_3 | _ => 0
private lemma ev_A_11_E_0 : ∀ k < 7910, |(laneInt 80 ev_A_11_Ep_0 ev_A_11_Em_0 k : ℝ) / 2 ^ 64 - 2 / Real.sqrt SG11.aR * Real.exp (-π * (1 / SG11.aR) * (((282 + k : ℤ) : ℝ) / 512) ^ 2) * ecoef ((((282 + k : ℤ) : ℝ)) * (-2 * π * (1 / SG11.aR) * (1 / (2 * 512)) / 512)) (-π * (1 / SG11.aR) * (1 / (2 * 512)) ^ 2) 0| ≤ ((50955943 : ℝ) / 2500000000000000000) := by
  have hrec := ev_A_11_rec; simp only [Bool.and_eq_true, beq_iff_eq] at hrec
  rcases hrec with ⟨⟨⟨⟨he0e, hd0e⟩, hdchk⟩, hechk⟩, hscchk⟩
  have he0 := exp_pi_near (by omega : 0 < 33554432) c_ev_A_11_e0
  have hd0 := exp_pi_near (by omega : 0 < 134217728) c_ev_A_11_d0
  have hw := exp_pi_near (by omega : 0 < 67108864) c_ev_A_11_w
  have hdw := checkScaleConstW_of_forall 80 80 18446743210155158740 0 64 36893488147419103232 7909 _ 0 _ 0 (fun k hk => by simpa using checkScaleConstChk_sound 256 80 80 18446743210155158740 0 64 36893488147419103232 31 0 7909 _ 0 _ 0 hdchk k (by omega) (by omega))
  have hew := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 7909 _ 0 _ 0 _ 0 (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 31 0 7909 _ 0 _ 0 _ 0 hechk k (by omega) (by omega))
  have hsc := checkScaleConstW_of_forall 80 80 1630477228166597777 0 64 36893488147419103232 7910 _ 0 _ 0 (fun k hk => by simpa using checkScaleConstChk_sound 256 80 80 1630477228166597777 0 64 36893488147419103232 31 0 7910 _ 0 _ 0 hscchk k (by omega) (by omega))
  have her := exp_rec_cert_sound (W := 80) (P := 64) (N := 7909) (tol := 36893488147419103232) (c := 1 / SG11.aR) (y0 := 282 / 512) (Δ := 1 / 512) (e0 := 16 / 2 ^ 64) (ew := 16 / 2 ^ 64) (by norm_num [SG11, SGroup.aR]) (by norm_num) (by norm_num) (by positivity) (by positivity) (by rw [he0e]; convert he0 using 3; simp [SG11, SGroup.aR]; ring) (by rw [hd0e]; convert hd0 using 3; simp [SG11, SGroup.aR]; ring) (by convert hw using 3; simp [SG11, SGroup.aR]; ring) hdw hew (by norm_num) (by norm_num)
  have hisq := isq_11_near
  have ha0 : 0 < SG11.aR := by norm_num [SG11, SGroup.aR]
  have hMc : |2 / Real.sqrt SG11.aR| ≤ (1630477228166597777 + 1 : ℝ) / 2 ^ 64 := by rw [abs_of_pos (by positivity)]; linarith only [(abs_le.mp hisq).1]
  have hss := scale_const_stream_sound hsc (by simpa using hisq) hMc (x := fun k => Real.exp (-π * (1 / SG11.aR) * ((282 : ℝ) / 512 + k * (1 / 512)) ^ 2)) (δx := 16 / 2 ^ 64 + (7909 : ℝ) * (2 * (16 / 2 ^ 64 + (7909 : ℝ) * (2 * (16 / 2 ^ 64) + (36893488147419103232 : ℝ) / 2 ^ 128)) + (36893488147419103232 : ℝ) / 2 ^ 128)) (fun k hk => by have h := her k (by omega); simp only [laneInt, lane_zero, Nat.cast_zero, sub_zero] at h ⊢; exact h.trans (by (have hkR : (k : ℝ) ≤ 7909 := by exact_mod_cast (by omega : k ≤ 7909)); push_cast; linarith only [hkR])) (by positivity) (by positivity)
  intro k hk; have hs := hss k hk; simp only [ev_A_11_Em_0, laneInt, lane_zero, Nat.cast_zero, sub_zero] at hs ⊢
  have hex1 : |Real.exp (-π * (1 / SG11.aR) * ((282 : ℝ) / 512 + k * (1 / 512)) ^ 2)| ≤ 1 := by rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.mpr (by rw [show -π * (1 / SG11.aR) * ((282 : ℝ) / 512 + k * (1 / 512)) ^ 2 = -(π * (1 / SG11.aR) * ((282 : ℝ) / 512 + k * (1 / 512)) ^ 2) by ring]; exact neg_nonpos.mpr (by positivity))
  simp only [ecoef_zero, mul_one, Int.cast_add, Int.cast_natCast, Int.cast_ofNat, show ((282 : ℝ) + k) / 512 = (282 : ℝ) / 512 + k * (1 / 512) by ring]
  exact hs.trans (by push_cast; linarith only [hex1])
private lemma ev_A_11_al : |(((0 : ℤ) - 431777206545 : ℤ) : ℝ) / 2 ^ 64 - (-2 * π * (1 / SG11.aR) * (1 / (2 * 512)) / 512)| ≤ 16 / 2 ^ 64 := by have h := pi_mul_near (by omega : 0 < 134217728) c_ev_A_11_al; convert h using 2; simp [SG11, SGroup.aR]; ring
private lemma ev_A_11_tb : |(((0 : ℤ) - 215888603272 : ℤ) : ℝ) / 2 ^ 64 - 2 * (-π * (1 / SG11.aR) * (1 / (2 * 512)) ^ 2)| ≤ 16 / 2 ^ 64 := by have h := pi_mul_near (by omega : 0 < 268435456) c_ev_A_11_tb; convert h using 2; simp [SG11, SGroup.aR]; ring
private lemma ev_A_11_E_1 : ∀ k < 7910, |(laneInt 80 ev_A_11_Ep_1 ev_A_11_Em_1 k : ℝ) / 2 ^ 64 - 2 / Real.sqrt SG11.aR * Real.exp (-π * (1 / SG11.aR) * (((282 + k : ℤ) : ℝ) / 512) ^ 2) * ecoef ((((282 + k : ℤ) : ℝ)) * (-2 * π * (1 / SG11.aR) * (1 / (2 * 512)) / 512)) (-π * (1 / SG11.aR) * (1 / (2 * 512)) ^ 2) 1| ≤ ((239798661 : ℝ) / 50000000000000000000000) := fun k hk => by
  have hb0 := ev_A_11_bd_0; simp only [Bool.and_eq_true] at hb0
  have hchk := checkEserStream_of_forall 80 64 1 36893488147419103232 0 431777206545 0 0 7910 282 0 0 ev_A_11_Ep_0 0 ev_A_11_Ep_1 ev_A_11_Em_1 (fun r hr => by simpa using checkEserChk_sound 256 80 64 1 36893488147419103232 0 431777206545 0 0 31 0 7910 282 0 0 _ _ _ _ ev_A_11_eser_1 r (by omega) (by omega))
  have hm := mul_idx_scale_sound (by omega : 0 < 1) hchk ev_A_11_al (u := fun r => 2 / Real.sqrt SG11.aR * Real.exp (-π * (1 / SG11.aR) * (((282 + r : ℤ) : ℝ) / 512) ^ 2)) (δu := ((50955943 : ℝ) / 2500000000000000000)) (Mu := (2 : ℝ) ^ 61 / 2 ^ 64 + ((50955943 : ℝ) / 2500000000000000000)) (fun r hr => by simpa [ev_A_11_Em_0, ecoef_zero] using ev_A_11_E_0 r hr) (fun r hr => abs_exact_le_of_cb (by omega) (by norm_num) hb0.1 hb0.2 (by simpa [ecoef_zero] using ev_A_11_E_0 r hr)) (by positivity) (by positivity) k hk
  rw [show 2 / Real.sqrt SG11.aR * Real.exp (-π * (1 / SG11.aR) * (((282 + k : ℤ) : ℝ) / 512) ^ 2) * ecoef ((((282 + k : ℤ) : ℝ)) * (-2 * π * (1 / SG11.aR) * (1 / (2 * 512)) / 512)) (-π * (1 / SG11.aR) * (1 / (2 * 512)) ^ 2) 1 = (((282 + k : ℤ) : ℝ)) * (-2 * π * (1 / SG11.aR) * (1 / (2 * 512)) / 512) * (2 / Real.sqrt SG11.aR * Real.exp (-π * (1 / SG11.aR) * (((282 + k : ℤ) : ℝ) / 512) ^ 2)) / (1 : ℕ) by simp [ecoef]; ring]
  refine hm.trans ?_
  have hkR : (k : ℝ) ≤ 7909 := by exact_mod_cast (by omega : k ≤ 7909)
  simp only [Int.cast_add, Int.cast_ofNat, Int.cast_natCast, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (282 : ℝ) + k)]
  norm_num; linarith only [hkR]
private lemma ev_A_11_E_2 : ∀ k < 7910, |(laneInt 80 ev_A_11_Ep_2 ev_A_11_Em_2 k : ℝ) / 2 ^ 64 - 2 / Real.sqrt SG11.aR * Real.exp (-π * (1 / SG11.aR) * (((282 + k : ℤ) : ℝ) / 512) ^ 2) * ecoef ((((282 + k : ℤ) : ℝ)) * (-2 * π * (1 / SG11.aR) * (1 / (2 * 512)) / 512)) (-π * (1 / SG11.aR) * (1 / (2 * 512)) ^ 2) 2| ≤ ((714545001 : ℝ) / 1000000000000000000000000000) := fun k hk => by
  have hb0 := ev_A_11_bd_0; have hb1 := ev_A_11_bd_1; simp only [Bool.and_eq_true] at hb0 hb1
  have hchk := checkEserStream_of_forall 80 64 2 36893488147419103232 0 431777206545 0 215888603272 7910 282 ev_A_11_Ep_0 ev_A_11_Em_0 ev_A_11_Ep_1 ev_A_11_Em_1 ev_A_11_Ep_2 ev_A_11_Em_2 (fun r hr => by simpa using checkEserChk_sound 256 80 64 2 36893488147419103232 0 431777206545 0 215888603272 31 0 7910 282 _ _ _ _ _ _ ev_A_11_eser_2 r (by omega) (by omega))
  have hm := eser_step_sound (p := 0) hchk ev_A_11_al ev_A_11_tb (base := fun r => 2 / Real.sqrt SG11.aR * Real.exp (-π * (1 / SG11.aR) * (((282 + r : ℤ) : ℝ) / 512) ^ 2)) (δ0 := ((50955943 : ℝ) / 2500000000000000000)) (δ1 := ((239798661 : ℝ) / 50000000000000000000000)) (M0 := (2 : ℝ) ^ 61 / 2 ^ 64 + ((50955943 : ℝ) / 2500000000000000000)) (M1 := (2 : ℝ) ^ 47 / 2 ^ 64 + ((239798661 : ℝ) / 50000000000000000000000)) ev_A_11_E_0 ev_A_11_E_1 (fun r hr => abs_exact_le_of_cb (by omega) (by norm_num) hb0.1 hb0.2 (ev_A_11_E_0 r hr)) (fun r hr => abs_exact_le_of_cb (by omega) (by norm_num) hb1.1 hb1.2 (ev_A_11_E_1 r hr)) (by positivity) (by positivity) (by positivity) (by positivity) k hk
  refine hm.trans ?_
  have hkR : (k : ℝ) ≤ 7909 := by exact_mod_cast (by omega : k ≤ 7909)
  simp only [Int.cast_add, Int.cast_ofNat, Int.cast_natCast, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (282 : ℝ) + k)]
  norm_num; linarith only [hkR]
private lemma ft_A_11_alu : |(((1768559438007110 : ℤ) - 0 : ℤ) : ℝ) / 2 ^ 64 - (2 * π * (1 / (2 * 512)) / 64)| ≤ 16 / 2 ^ 64 := by have h := pi_mul_near (by omega : 0 < 32768) c_ft_A_11_alu; convert h using 2; ring
private lemma ft_A_11_u_snd_0 : ∀ k < 97, |(laneInt 80 ft_A_11_up_0 ft_A_11_um_0 k : ℝ) / 2 ^ 64 - SG11.cR k * (2 * π * SG11.sR k * (1 / (2 * 512))) ^ 0 / (Nat.factorial 0 : ℝ)| ≤ 0 := fun k _ => by
  simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one, ft_A_11_up_0, ft_A_11_um_0]
  rw [laneInt_shiftLeft_16 (fun r => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) g11_cp_bd r) (Nat.pow_le_pow_right (by omega) (by omega))) (fun r => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) g11_cm_bd r) (Nat.pow_le_pow_right (by omega) (by omega))), SGroup.cR]
  dsimp only [SG11]; rw [sub_self, abs_zero]
private lemma ft_A_11_T_0 : ∀ r < 8192, |(laneInt 80 ft_A_11_Tp_0 ft_A_11_Tm_0 r : ℝ) / 2 ^ 64 - (∑ k ∈ range 97, I ^ 0 * Complex.ofReal (SG11.cR k * (2 * π * SG11.sR k * (1 / (2 * 512))) ^ 0 / (Nat.factorial 0 : ℝ)) * Complex.exp (2 * π * I * (k : ℂ) * (r : ℂ) / ((32768 : ℕ) : ℂ))).re| ≤ ((783352981 : ℝ) / 10000000000000000) := by
  have hch_bd := ch32768_bd; simp only [Bool.and_eq_true] at hch_bd
  rcases hch_bd with ⟨⟨⟨hcrp_b, hcrm_b⟩, hcip_b⟩, hcim_b⟩
  have ha_c := ft_A_11_a_0; simp only [Bool.and_eq_true] at ha_c
  rcases ha_c with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hup_b, hum_b⟩, harp_b⟩, harm_b⟩, haip_b⟩, haim_b⟩, _⟩, _⟩, hmr⟩, hmi⟩
  have hmrw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 97 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 1 0 97 _ _ _ _ _ _ hmr k (by omega) (by omega))
  have hmiw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 97 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 1 0 97 _ _ _ _ _ _ hmi k (by omega) (by omega))
  have ha_s := mul_real_chirp_sound hmrw hmiw ft_A_11_u_snd_0 (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hup_b hum_b (ft_A_11_u_snd_0 k hk)) (fun k hk => ch32768_sound k (by omega)) (fun k _ => by rw [show π * I * ((k : ℂ) ^ 2) / 32768 = (((π * ((k : ℝ) ^ 2) / 32768 : ℝ) : ℂ)) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]) (by positivity) (by positivity)
  have hL1p : ∑ k ∈ range 97, |SG11.cR k * (2 * π * SG11.sR k * (1 / (2 * 512))) ^ 0 / (Nat.factorial 0 : ℝ)| ≤ ((8629824051435399 : ℝ) / 2 ^ 48) * (2 * π * (96 / 64) * (1 / (2 * 512))) ^ 0 / (Nat.factorial 0 : ℝ) := by
    calc _ ≤ ∑ k ∈ range 97, |SG11.cR k| * ((2 * π * (96 / 64) * (1 / (2 * 512))) ^ 0 / (Nat.factorial 0 : ℝ)) := Finset.sum_le_sum fun k hk => by
          have hsr0 : 0 ≤ SG11.sR k := by unfold SGroup.sR; positivity
          rw [abs_div, abs_mul, abs_pow, abs_of_nonneg (a := 2 * π * SG11.sR k * (1 / (2 * 512))) (by positivity), abs_of_pos (a := (Nat.factorial 0 : ℝ)) (Nat.cast_pos.mpr (Nat.factorial_pos 0)), mul_div_assoc]
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 0) (by positivity)) (abs_nonneg _)
          have hsk : SG11.sR k ≤ (96 : ℝ) / 64 := by simp only [SG11, SGroup.sR, Nat.zero_add]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by have := Finset.mem_range.mp hk; omega : k ≤ 96)) (by positivity)
          have : 0 ≤ π := pi_pos.le; nlinarith only [hsk, this]
      _ = (∑ k ∈ range 97, |SG11.cR k|) * _ := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right SG11_l1 (by positivity)
  have hbt := bluestein_cert_sound (K := 97) (M := 32768) (shift := 96) (lenOut := 8192) (B := 65) (tol := 680564733841876926926749214863536422912) (cs := 256) (chunks := 32) (p := 0) (by omega) (by omega) rfl (by omega) (by norm_num) (by norm_num) (by norm_num) (fun k _ => cb_lane (by omega) (by norm_num) harp_b k) (fun k _ => cb_lane (by omega) (by norm_num) harm_b k) (fun k _ => cb_lane (by omega) (by norm_num) haip_b k) (fun k _ => cb_lane (by omega) (by norm_num) haim_b k) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrp_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrm_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcip_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcim_b d) (Nat.pow_le_pow_right (by omega) (by omega))) ha_s hL1p (fun d hd => ch32768_sound d (by omega)) (fun r hr => by rw [rotChirp_mod4 0]; exact norm_rotChirp_0 (ch32768_sound r (by omega))) (by positivity) (by positivity) ft_A_11_conv_0
  intro r hr; refine (hbt r hr).trans ?_; norm_num [Nat.factorial]
private lemma ft_A_11_u_snd_1 : ∀ k < 97, |(laneInt 80 ft_A_11_up_1 ft_A_11_um_1 k : ℝ) / 2 ^ 64 - SG11.cR k * (2 * π * SG11.sR k * (1 / (2 * 512))) ^ 1 / (Nat.factorial 1 : ℝ)| ≤ ((833751471 : ℝ) / 10000000000000000000000000) := fun k hk => by
  have hap := ft_A_11_a_0; simp only [Bool.and_eq_true] at hap
  have hchk := checkEserStream_of_forall 80 64 1 36893488147419103232 1768559438007110 0 0 0 97 0 0 0 ft_A_11_up_0 ft_A_11_um_0 ft_A_11_up_1 ft_A_11_um_1 (fun r hr => by simpa using checkEserChk_sound 256 80 64 1 36893488147419103232 1768559438007110 0 0 0 1 0 97 0 0 0 _ _ _ _ ft_A_11_u_1 r (by omega) (by omega))
  have hm := mul_idx_scale_sound (by omega : 0 < 1) hchk ft_A_11_alu (u := fun r => SG11.cR r * (2 * π * SG11.sR r * (1 / (2 * 512))) ^ 0 / (Nat.factorial 0 : ℝ)) (δu := 0) (Mu := (2 : ℝ) ^ 64 / 2 ^ 64 + 0) ft_A_11_u_snd_0 (fun r hr => abs_exact_le_of_cb (by omega) (by norm_num) hap.1.1.1.1.1.1.1.1.1 hap.1.1.1.1.1.1.1.1.2 (ft_A_11_u_snd_0 r hr)) (by positivity) (by positivity) k hk
  rw [show SG11.cR k * (2 * π * SG11.sR k * (1 / (2 * 512))) ^ 1 / (Nat.factorial 1 : ℝ) = ((0 + (k : ℤ) : ℤ) : ℝ) * (2 * π * (1 / (2 * 512)) / 64) * (SG11.cR k * (2 * π * SG11.sR k * (1 / (2 * 512))) ^ 0 / (Nat.factorial 0 : ℝ)) / (1 : ℕ) by simp only [SG11, SGroup.sR, Nat.zero_add, Nat.factorial_succ, pow_succ]; push_cast; ring]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
  have hkR : (k : ℝ) ≤ 96 := by exact_mod_cast (by omega : k ≤ 96)
  norm_num; linarith only [hkR]
private lemma ft_A_11_T_1 : ∀ r < 8192, |(laneInt 80 ft_A_11_Tp_1 ft_A_11_Tm_1 r : ℝ) / 2 ^ 64 - (∑ k ∈ range 97, I ^ 1 * Complex.ofReal (SG11.cR k * (2 * π * SG11.sR k * (1 / (2 * 512))) ^ 1 / (Nat.factorial 1 : ℝ)) * Complex.exp (2 * π * I * (k : ℂ) * (r : ℂ) / ((32768 : ℕ) : ℂ))).re| ≤ ((327108739 : ℝ) / 500000000000000000) := by
  have hch_bd := ch32768_bd; simp only [Bool.and_eq_true] at hch_bd
  rcases hch_bd with ⟨⟨⟨hcrp_b, hcrm_b⟩, hcip_b⟩, hcim_b⟩
  have ha_c := ft_A_11_a_1; simp only [Bool.and_eq_true] at ha_c
  rcases ha_c with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hup_b, hum_b⟩, harp_b⟩, harm_b⟩, haip_b⟩, haim_b⟩, _⟩, _⟩, hmr⟩, hmi⟩
  have hmrw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 97 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 1 0 97 _ _ _ _ _ _ hmr k (by omega) (by omega))
  have hmiw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 97 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 1 0 97 _ _ _ _ _ _ hmi k (by omega) (by omega))
  have ha_s := mul_real_chirp_sound hmrw hmiw ft_A_11_u_snd_1 (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hup_b hum_b (ft_A_11_u_snd_1 k hk)) (fun k hk => ch32768_sound k (by omega)) (fun k _ => by rw [show π * I * ((k : ℂ) ^ 2) / 32768 = (((π * ((k : ℝ) ^ 2) / 32768 : ℝ) : ℂ)) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]) (by positivity) (by positivity)
  have hL1p : ∑ k ∈ range 97, |SG11.cR k * (2 * π * SG11.sR k * (1 / (2 * 512))) ^ 1 / (Nat.factorial 1 : ℝ)| ≤ ((8629824051435399 : ℝ) / 2 ^ 48) * (2 * π * (96 / 64) * (1 / (2 * 512))) ^ 1 / (Nat.factorial 1 : ℝ) := by
    calc _ ≤ ∑ k ∈ range 97, |SG11.cR k| * ((2 * π * (96 / 64) * (1 / (2 * 512))) ^ 1 / (Nat.factorial 1 : ℝ)) := Finset.sum_le_sum fun k hk => by
          have hsr0 : 0 ≤ SG11.sR k := by unfold SGroup.sR; positivity
          rw [abs_div, abs_mul, abs_pow, abs_of_nonneg (a := 2 * π * SG11.sR k * (1 / (2 * 512))) (by positivity), abs_of_pos (a := (Nat.factorial 1 : ℝ)) (Nat.cast_pos.mpr (Nat.factorial_pos 1)), mul_div_assoc]
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 1) (by positivity)) (abs_nonneg _)
          have hsk : SG11.sR k ≤ (96 : ℝ) / 64 := by simp only [SG11, SGroup.sR, Nat.zero_add]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by have := Finset.mem_range.mp hk; omega : k ≤ 96)) (by positivity)
          have : 0 ≤ π := pi_pos.le; nlinarith only [hsk, this]
      _ = (∑ k ∈ range 97, |SG11.cR k|) * _ := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right SG11_l1 (by positivity)
  have hbt := bluestein_cert_sound (K := 97) (M := 32768) (shift := 96) (lenOut := 8192) (B := 65) (tol := 680564733841876926926749214863536422912) (cs := 256) (chunks := 32) (p := 1) (by omega) (by omega) rfl (by omega) (by norm_num) (by norm_num) (by norm_num) (fun k _ => cb_lane (by omega) (by norm_num) harp_b k) (fun k _ => cb_lane (by omega) (by norm_num) harm_b k) (fun k _ => cb_lane (by omega) (by norm_num) haip_b k) (fun k _ => cb_lane (by omega) (by norm_num) haim_b k) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrp_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrm_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcip_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcim_b d) (Nat.pow_le_pow_right (by omega) (by omega))) ha_s hL1p (fun d hd => ch32768_sound d (by omega)) (fun r hr => by rw [rotChirp_mod4 1]; exact norm_rotChirp_1 (ch32768_sound r (by omega))) (by positivity) (by positivity) ft_A_11_conv_1
  have hpi := pi_bounds
  have hpow : (2 * π * (96 / 64) * (1 / (2 * 512))) ^ 1 ≤ (2 * (3141593 / 1000000) * (96 / 64) * (1 / (2 * 512))) ^ 1 := pow_le_pow_left₀ (by positivity) (by linarith only [hpi.2]) 1
  intro r hr; refine (hbt r hr).trans ?_
  norm_num [Nat.factorial] at hpow ⊢; linarith only [hpow]
private lemma ft_A_11_u_snd_2 : ∀ k < 97, |(laneInt 80 ft_A_11_up_2 ft_A_11_um_2 k : ℝ) / 2 ^ 64 - SG11.cR k * (2 * π * SG11.sR k * (1 / (2 * 512))) ^ 2 / (Nat.factorial 2 : ℝ)| ≤ ((381579191 : ℝ) / 500000000000000000000000000) := fun k hk => by
  have hap := ft_A_11_a_1; simp only [Bool.and_eq_true] at hap
  have hchk := checkEserStream_of_forall 80 64 2 36893488147419103232 1768559438007110 0 0 0 97 0 0 0 ft_A_11_up_1 ft_A_11_um_1 ft_A_11_up_2 ft_A_11_um_2 (fun r hr => by simpa using checkEserChk_sound 256 80 64 2 36893488147419103232 1768559438007110 0 0 0 1 0 97 0 0 0 _ _ _ _ ft_A_11_u_2 r (by omega) (by omega))
  have hm := mul_idx_scale_sound (by omega : 0 < 2) hchk ft_A_11_alu (u := fun r => SG11.cR r * (2 * π * SG11.sR r * (1 / (2 * 512))) ^ 1 / (Nat.factorial 1 : ℝ)) (δu := ((833751471 : ℝ) / 10000000000000000000000000)) (Mu := (2 : ℝ) ^ 57 / 2 ^ 64 + ((833751471 : ℝ) / 10000000000000000000000000)) ft_A_11_u_snd_1 (fun r hr => abs_exact_le_of_cb (by omega) (by norm_num) hap.1.1.1.1.1.1.1.1.1 hap.1.1.1.1.1.1.1.1.2 (ft_A_11_u_snd_1 r hr)) (by positivity) (by positivity) k hk
  rw [show SG11.cR k * (2 * π * SG11.sR k * (1 / (2 * 512))) ^ 2 / (Nat.factorial 2 : ℝ) = ((0 + (k : ℤ) : ℤ) : ℝ) * (2 * π * (1 / (2 * 512)) / 64) * (SG11.cR k * (2 * π * SG11.sR k * (1 / (2 * 512))) ^ 1 / (Nat.factorial 1 : ℝ)) / (2 : ℕ) by simp only [SG11, SGroup.sR, Nat.zero_add, Nat.factorial_succ, pow_succ]; push_cast; ring]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
  have hkR : (k : ℝ) ≤ 96 := by exact_mod_cast (by omega : k ≤ 96)
  norm_num; linarith only [hkR]
private lemma ft_A_11_T_2 : ∀ r < 8192, |(laneInt 80 ft_A_11_Tp_2 ft_A_11_Tm_2 r : ℝ) / 2 ^ 64 - (∑ k ∈ range 97, I ^ 2 * Complex.ofReal (SG11.cR k * (2 * π * SG11.sR k * (1 / (2 * 512))) ^ 2 / (Nat.factorial 2 : ℝ)) * Complex.exp (2 * π * I * (k : ℂ) * (r : ℂ) / ((32768 : ℕ) : ℂ))).re| ≤ ((105364163 : ℝ) / 25000000000000000000) := by
  have hch_bd := ch32768_bd; simp only [Bool.and_eq_true] at hch_bd
  rcases hch_bd with ⟨⟨⟨hcrp_b, hcrm_b⟩, hcip_b⟩, hcim_b⟩
  have ha_c := ft_A_11_a_2; simp only [Bool.and_eq_true] at ha_c
  rcases ha_c with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hup_b, hum_b⟩, harp_b⟩, harm_b⟩, haip_b⟩, haim_b⟩, _⟩, _⟩, hmr⟩, hmi⟩
  have hmrw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 97 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 1 0 97 _ _ _ _ _ _ hmr k (by omega) (by omega))
  have hmiw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 97 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 1 0 97 _ _ _ _ _ _ hmi k (by omega) (by omega))
  have ha_s := mul_real_chirp_sound hmrw hmiw ft_A_11_u_snd_2 (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hup_b hum_b (ft_A_11_u_snd_2 k hk)) (fun k hk => ch32768_sound k (by omega)) (fun k _ => by rw [show π * I * ((k : ℂ) ^ 2) / 32768 = (((π * ((k : ℝ) ^ 2) / 32768 : ℝ) : ℂ)) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]) (by positivity) (by positivity)
  have hL1p : ∑ k ∈ range 97, |SG11.cR k * (2 * π * SG11.sR k * (1 / (2 * 512))) ^ 2 / (Nat.factorial 2 : ℝ)| ≤ ((8629824051435399 : ℝ) / 2 ^ 48) * (2 * π * (96 / 64) * (1 / (2 * 512))) ^ 2 / (Nat.factorial 2 : ℝ) := by
    calc _ ≤ ∑ k ∈ range 97, |SG11.cR k| * ((2 * π * (96 / 64) * (1 / (2 * 512))) ^ 2 / (Nat.factorial 2 : ℝ)) := Finset.sum_le_sum fun k hk => by
          have hsr0 : 0 ≤ SG11.sR k := by unfold SGroup.sR; positivity
          rw [abs_div, abs_mul, abs_pow, abs_of_nonneg (a := 2 * π * SG11.sR k * (1 / (2 * 512))) (by positivity), abs_of_pos (a := (Nat.factorial 2 : ℝ)) (Nat.cast_pos.mpr (Nat.factorial_pos 2)), mul_div_assoc]
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 2) (by positivity)) (abs_nonneg _)
          have hsk : SG11.sR k ≤ (96 : ℝ) / 64 := by simp only [SG11, SGroup.sR, Nat.zero_add]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by have := Finset.mem_range.mp hk; omega : k ≤ 96)) (by positivity)
          have : 0 ≤ π := pi_pos.le; nlinarith only [hsk, this]
      _ = (∑ k ∈ range 97, |SG11.cR k|) * _ := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right SG11_l1 (by positivity)
  have hbt := bluestein_cert_sound (K := 97) (M := 32768) (shift := 96) (lenOut := 8192) (B := 65) (tol := 680564733841876926926749214863536422912) (cs := 256) (chunks := 32) (p := 2) (by omega) (by omega) rfl (by omega) (by norm_num) (by norm_num) (by norm_num) (fun k _ => cb_lane (by omega) (by norm_num) harp_b k) (fun k _ => cb_lane (by omega) (by norm_num) harm_b k) (fun k _ => cb_lane (by omega) (by norm_num) haip_b k) (fun k _ => cb_lane (by omega) (by norm_num) haim_b k) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrp_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrm_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcip_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcim_b d) (Nat.pow_le_pow_right (by omega) (by omega))) ha_s hL1p (fun d hd => ch32768_sound d (by omega)) (fun r hr => by rw [rotChirp_mod4 2]; exact norm_rotChirp_2 (ch32768_sound r (by omega))) (by positivity) (by positivity) ft_A_11_conv_2
  have hpi := pi_bounds
  have hpow : (2 * π * (96 / 64) * (1 / (2 * 512))) ^ 2 ≤ (2 * (3141593 / 1000000) * (96 / 64) * (1 / (2 * 512))) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith only [hpi.2]) 2
  intro r hr; refine (hbt r hr).trans ?_
  norm_num [Nat.factorial] at hpow ⊢; linarith only [hpow]
private lemma ft_A_11_u_snd_3 : ∀ k < 97, |(laneInt 80 ft_A_11_up_3 ft_A_11_um_3 k : ℝ) / 2 ^ 64 - SG11.cR k * (2 * π * SG11.sR k * (1 / (2 * 512))) ^ 3 / (Nat.factorial 3 : ℝ)| ≤ ((36403447 : ℝ) / 625000000000000000000000000) := fun k hk => by
  have hap := ft_A_11_a_2; simp only [Bool.and_eq_true] at hap
  have hchk := checkEserStream_of_forall 80 64 3 55340232221128654848 1768559438007110 0 0 0 97 0 0 0 ft_A_11_up_2 ft_A_11_um_2 ft_A_11_up_3 ft_A_11_um_3 (fun r hr => by simpa using checkEserChk_sound 256 80 64 3 55340232221128654848 1768559438007110 0 0 0 1 0 97 0 0 0 _ _ _ _ ft_A_11_u_3 r (by omega) (by omega))
  have hm := mul_idx_scale_sound (by omega : 0 < 3) hchk ft_A_11_alu (u := fun r => SG11.cR r * (2 * π * SG11.sR r * (1 / (2 * 512))) ^ 2 / (Nat.factorial 2 : ℝ)) (δu := ((381579191 : ℝ) / 500000000000000000000000000)) (Mu := (2 : ℝ) ^ 50 / 2 ^ 64 + ((381579191 : ℝ) / 500000000000000000000000000)) ft_A_11_u_snd_2 (fun r hr => abs_exact_le_of_cb (by omega) (by norm_num) hap.1.1.1.1.1.1.1.1.1 hap.1.1.1.1.1.1.1.1.2 (ft_A_11_u_snd_2 r hr)) (by positivity) (by positivity) k hk
  rw [show SG11.cR k * (2 * π * SG11.sR k * (1 / (2 * 512))) ^ 3 / (Nat.factorial 3 : ℝ) = ((0 + (k : ℤ) : ℤ) : ℝ) * (2 * π * (1 / (2 * 512)) / 64) * (SG11.cR k * (2 * π * SG11.sR k * (1 / (2 * 512))) ^ 2 / (Nat.factorial 2 : ℝ)) / (3 : ℕ) by simp only [SG11, SGroup.sR, Nat.zero_add, Nat.factorial_succ, pow_succ]; push_cast; ring]
  refine hm.trans ?_
  simp only [zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
  have hkR : (k : ℝ) ≤ 96 := by exact_mod_cast (by omega : k ≤ 96)
  norm_num; linarith only [hkR]
private lemma ft_A_11_T_3 : ∀ r < 8192, |(laneInt 80 ft_A_11_Tp_3 ft_A_11_Tm_3 r : ℝ) / 2 ^ 64 - (∑ k ∈ range 97, I ^ 3 * Complex.ofReal (SG11.cR k * (2 * π * SG11.sR k * (1 / (2 * 512))) ^ 3 / (Nat.factorial 3 : ℝ)) * Complex.exp (2 * π * I * (k : ℂ) * (r : ℂ) / ((32768 : ℕ) : ℂ))).re| ≤ ((969083577 : ℝ) / 100000000000000000000000) := by
  have hch_bd := ch32768_bd; simp only [Bool.and_eq_true] at hch_bd
  rcases hch_bd with ⟨⟨⟨hcrp_b, hcrm_b⟩, hcip_b⟩, hcim_b⟩
  have ha_c := ft_A_11_a_3; simp only [Bool.and_eq_true] at ha_c
  rcases ha_c with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hup_b, hum_b⟩, harp_b⟩, harm_b⟩, haip_b⟩, haim_b⟩, _⟩, _⟩, hmr⟩, hmi⟩
  have hmrw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 97 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 1 0 97 _ _ _ _ _ _ hmr k (by omega) (by omega))
  have hmiw := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 97 _ _ _ _ _ _ (fun k hk => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 1 0 97 _ _ _ _ _ _ hmi k (by omega) (by omega))
  have ha_s := mul_real_chirp_sound hmrw hmiw ft_A_11_u_snd_3 (fun k hk => abs_exact_le_of_cb (by omega) (by norm_num) hup_b hum_b (ft_A_11_u_snd_3 k hk)) (fun k hk => ch32768_sound k (by omega)) (fun k _ => by rw [show π * I * ((k : ℂ) ^ 2) / 32768 = (((π * ((k : ℝ) ^ 2) / 32768 : ℝ) : ℂ)) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]) (by positivity) (by positivity)
  have hL1p : ∑ k ∈ range 97, |SG11.cR k * (2 * π * SG11.sR k * (1 / (2 * 512))) ^ 3 / (Nat.factorial 3 : ℝ)| ≤ ((8629824051435399 : ℝ) / 2 ^ 48) * (2 * π * (96 / 64) * (1 / (2 * 512))) ^ 3 / (Nat.factorial 3 : ℝ) := by
    calc _ ≤ ∑ k ∈ range 97, |SG11.cR k| * ((2 * π * (96 / 64) * (1 / (2 * 512))) ^ 3 / (Nat.factorial 3 : ℝ)) := Finset.sum_le_sum fun k hk => by
          have hsr0 : 0 ≤ SG11.sR k := by unfold SGroup.sR; positivity
          rw [abs_div, abs_mul, abs_pow, abs_of_nonneg (a := 2 * π * SG11.sR k * (1 / (2 * 512))) (by positivity), abs_of_pos (a := (Nat.factorial 3 : ℝ)) (Nat.cast_pos.mpr (Nat.factorial_pos 3)), mul_div_assoc]
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 3) (by positivity)) (abs_nonneg _)
          have hsk : SG11.sR k ≤ (96 : ℝ) / 64 := by simp only [SG11, SGroup.sR, Nat.zero_add]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by have := Finset.mem_range.mp hk; omega : k ≤ 96)) (by positivity)
          have : 0 ≤ π := pi_pos.le; nlinarith only [hsk, this]
      _ = (∑ k ∈ range 97, |SG11.cR k|) * _ := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right SG11_l1 (by positivity)
  have hbt := bluestein_cert_sound (K := 97) (M := 32768) (shift := 96) (lenOut := 8192) (B := 65) (tol := 680564733841876926926749214863536422912) (cs := 256) (chunks := 32) (p := 3) (by omega) (by omega) rfl (by omega) (by norm_num) (by norm_num) (by norm_num) (fun k _ => cb_lane (by omega) (by norm_num) harp_b k) (fun k _ => cb_lane (by omega) (by norm_num) harm_b k) (fun k _ => cb_lane (by omega) (by norm_num) haip_b k) (fun k _ => cb_lane (by omega) (by norm_num) haim_b k) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrp_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcrm_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcip_b d) (Nat.pow_le_pow_right (by omega) (by omega))) (fun d _ => lt_of_lt_of_le (cb_lane (by omega) (by norm_num) hcim_b d) (Nat.pow_le_pow_right (by omega) (by omega))) ha_s hL1p (fun d hd => ch32768_sound d (by omega)) (fun r hr => by rw [rotChirp_mod4 3]; exact norm_rotChirp_3 (ch32768_sound r (by omega))) (by positivity) (by positivity) ft_A_11_conv_3
  have hpi := pi_bounds
  have hpow : (2 * π * (96 / 64) * (1 / (2 * 512))) ^ 3 ≤ (2 * (3141593 / 1000000) * (96 / 64) * (1 / (2 * 512))) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith only [hpi.2]) 3
  intro r hr; refine (hbt r hr).trans ?_
  norm_num [Nat.factorial] at hpow ⊢; linarith only [hpow]
theorem ft_A_11_sound {j : ℕ} (hj1 : 282 ≤ j) (hj2 : j < 8192) {u : ℝ} (hu : |u| ≤ 1) :
    |SG11.fourier ((j : ℝ) / 512 + u / (2 * 512)) -
      ∑ i ∈ range (14 + 1), (∑ q ∈ range (i + 1),
        (if q < 3 then (laneInt 80 (ev_A_11_EpFn q) (ev_A_11_EmFn q) (j - 282) : ℝ) / 2 ^ 64 else 0) *
        (if i - q < 4 then (laneInt 80 (ft_A_11_TpFn (i - q)) (ft_A_11_TmFn (i - q)) (j % 32768) : ℝ) / 2 ^ 64 else 0)) * u ^ i| ≤ ((1165212053 : ℝ) / 100000000000000000) := by
  have hpi := pi_bounds; have ha0 : 0 < SG11.aR := by norm_num [SG11, SGroup.aR]
  have henv := env_taylor_sound (a := SG11.aR) (η := 1 / (2 * 512)) (A := ((191757 : ℝ) / 1000000000)) (B := ((585227 : ℝ) / 100000000000000)) (ylo := ((563 : ℝ) / 1024)) (y0 := (j : ℝ) / 512) (mE := 2) (Ep := ev_A_11_EpFn) (Em := ev_A_11_EmFn) (δE := fun q => match q with | 0 => ((50955943 : ℝ) / 2500000000000000000) | 1 => ((239798661 : ℝ) / 50000000000000000000000) | 2 => ((714545001 : ℝ) / 1000000000000000000000000000) | _ => 0) ha0 (by positivity) (by norm_num) (by (have hjR : (282 : ℝ) ≤ j := by exact_mod_cast hj1); linarith only [hjR]) (fun x hx => by (have hjR : (j : ℝ) ≤ 8191 := by exact_mod_cast (by omega : j ≤ 8191)); (have hx0 : 0 ≤ x := by (have hj0R : (282 : ℝ) ≤ j := by exact_mod_cast hj1); linarith only [hx.1, hj0R]); (have hxb : x ≤ (8191 : ℝ) / 512 + 1 / (2 * 512) := by linarith only [hx.2, hjR]); rw [abs_of_nonneg (by positivity)]; simp only [SG11, SGroup.aR]; push_cast; nlinarith only [hxb, hx0, hpi.2, pi_pos]) (by simp only [SG11, SGroup.aR]; push_cast; linarith only [hpi.2]) (j - 282) (fun q hq => by match q with | 0 => rw [env_eq_base SG11.aR 512 282 (j - 282) j 0 (by omega)]; exact ev_A_11_E_0 (j - 282) (by omega) | 1 => rw [env_eq_base SG11.aR 512 282 (j - 282) j 1 (by omega)]; exact ev_A_11_E_1 (j - 282) (by omega) | 2 => rw [env_eq_base SG11.aR 512 282 (j - 282) j 2 (by omega)]; exact ev_A_11_E_2 (j - 282) (by omega) | _ + 3 => omega) hu
  have hecE : ecoef ((191757 : ℝ) / 1000000000) ((585227 : ℝ) / 100000000000000) (2 + 1) ≤ ((11486943 : ℝ) / 5000000000000000000) := by simpa using ecoef_le_of_rat ((191757 : ℚ) / 1000000000) ((585227 : ℚ) / 100000000000000) ((11486943 : ℚ) / 5000000000000000000) (2 + 1) (by decide +kernel)
  have hey : Real.exp (-π * (((563 : ℝ) / 1024)) ^ 2 / SG11.aR) ≤ ((50407 : ℝ) / 50000) := by
    have h := exp_pi_le (by omega : 0 < 536870912) (by positivity : 0 < 50000) c_ev_A_11_eylo; push_cast at h
    rw [show -π * (((563 : ℝ) / 1024)) ^ 2 / SG11.aR = π * ((((-316969) : ℝ) / 536870912)) by simp [SG11, SGroup.aR]; ring]; exact h
  have htrig := group_fourier_taylor (G := SG11) (Q := 512) (M := 32768) (mT := 3) (η := 1 / (2 * 512)) (smax := 96 / 64) (Tp := ft_A_11_TpFn) (Tm := ft_A_11_TmFn) (δT := fun p => match p with | 0 => ((783352981 : ℝ) / 10000000000000000) | 1 => ((327108739 : ℝ) / 500000000000000000) | 2 => ((105364163 : ℝ) / 25000000000000000000) | 3 => ((969083577 : ℝ) / 100000000000000000000000) | _ => 0) rfl (by omega) (by norm_num [SG11]) (by norm_num [SG11]) (by positivity) (by norm_num) SG11_l1 (fun k hk => by simp only [SG11, SGroup.sR, Nat.zero_add]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by (dsimp [SG11] at hk); omega : k ≤ 96)) (by positivity)) j (fun p hp => by (have hmod : j % 32768 < 8192 := by rw [Nat.mod_eq_of_lt (by omega : j < 32768)]; omega); match p with | 0 => exact ft_A_11_T_0 (j % 32768) hmod | 1 => exact ft_A_11_T_1 (j % 32768) hmod | 2 => exact ft_A_11_T_2 (j % 32768) hmod | 3 => exact ft_A_11_T_3 (j % 32768) hmod | _ + 4 => omega) hu
  have hfg := fourier_group_prod_err (G := SG11) (m := 14) (mE := 2) (mT := 3) (Q := 512) (M := 32768) (j := j) (t := j - 282) (η := 1 / (2 * 512)) (Emax := ∑ q ∈ range (2 + 1), (fun q => match q with | 0 => (2 : ℝ) ^ 61 / 2 ^ 64 | 1 => (2 : ℝ) ^ 47 / 2 ^ 64 | 2 => (2 : ℝ) ^ 34 / 2 ^ 64 | _ => 0) q) (Ebd := fun q => match q with | 0 => (2 : ℝ) ^ 61 / 2 ^ 64 | 1 => (2 : ℝ) ^ 47 / 2 ^ 64 | 2 => (2 : ℝ) ^ 34 / 2 ^ 64 | _ => 0) (Tbd := fun r => match r with | 0 => (2 : ℝ) ^ 69 / 2 ^ 64 | 1 => (2 : ℝ) ^ 62 / 2 ^ 64 | 2 => (2 : ℝ) ^ 54 / 2 ^ 64 | 3 => (2 : ℝ) ^ 45 / 2 ^ 64 | _ => 0) hu ((abs_nonneg _).trans henv) ((abs_nonneg _).trans htrig) (by simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]; norm_num) SG11_l1 henv htrig (fun q hq => by match q with | 0 => have hb := ev_A_11_bd_0; simp only [Bool.and_eq_true] at hb; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]; exact div_le_div_of_nonneg_right (cb_laneInt_abs (by omega) (by norm_num) hb.1 hb.2 _) (by positivity) | 1 => have hb := ev_A_11_bd_1; simp only [Bool.and_eq_true] at hb; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]; exact div_le_div_of_nonneg_right (cb_laneInt_abs (by omega) (by norm_num) hb.1 hb.2 _) (by positivity) | 2 => have hb := ev_A_11_bd_2; simp only [Bool.and_eq_true] at hb; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]; exact div_le_div_of_nonneg_right (cb_laneInt_abs (by omega) (by norm_num) hb.1 hb.2 _) (by positivity) | _ + 3 => omega) (fun r hr => by match r with | 0 => have hb := ft_A_11_a_0; simp only [Bool.and_eq_true] at hb; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]; exact div_le_div_of_nonneg_right (cb_laneInt_abs (by omega) (by norm_num) hb.1.1.1.2 hb.1.1.2 _) (by positivity) | 1 => have hb := ft_A_11_a_1; simp only [Bool.and_eq_true] at hb; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]; exact div_le_div_of_nonneg_right (cb_laneInt_abs (by omega) (by norm_num) hb.1.1.1.2 hb.1.1.2 _) (by positivity) | 2 => have hb := ft_A_11_a_2; simp only [Bool.and_eq_true] at hb; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]; exact div_le_div_of_nonneg_right (cb_laneInt_abs (by omega) (by norm_num) hb.1.1.1.2 hb.1.1.2 _) (by positivity) | 3 => have hb := ft_A_11_a_3; simp only [Bool.and_eq_true] at hb; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]; exact div_le_div_of_nonneg_right (cb_laneInt_abs (by omega) (by norm_num) hb.1.1.1.2 hb.1.1.2 _) (by positivity) | _ + 4 => omega) le_rfl
  rw [show u / (2 * (512 : ℝ)) = 1 / (2 * 512) * u by ring]
  refine hfg.trans ?_
  have hpowT : (2 * π * (96 / 64) * (1 / (2 * 512))) ^ (3 + 1) ≤ (2 * (3141593 / 1000000) * (96 / 64) * (1 / (2 * 512))) ^ (3 + 1) := pow_le_pow_left₀ (by positivity) (by linarith only [hpi.2]) (3 + 1)
  have hsq_le : 2 / Real.sqrt SG11.aR ≤ (1630477228166597777 + 1 : ℝ) / 2 ^ 64 := by linarith only [(abs_le.mp isq_11_near).1]
  have hprod1 : 2 / Real.sqrt SG11.aR * Real.exp (-π * (((563 : ℝ) / 1024)) ^ 2 / SG11.aR) ≤ ((1630477228166597777 + 1 : ℝ) / 2 ^ 64) * ((50407 : ℝ) / 50000) := mul_le_mul hsq_le hey (Real.exp_nonneg _) (by positivity)
  have hprod2 : 2 / Real.sqrt SG11.aR * Real.exp (-π * (((563 : ℝ) / 1024)) ^ 2 / SG11.aR) * ecoef ((191757 : ℝ) / 1000000000) ((585227 : ℝ) / 100000000000000) (2 + 1) ≤ ((1630477228166597777 + 1 : ℝ) / 2 ^ 64) * ((50407 : ℝ) / 50000) * ((11486943 : ℝ) / 5000000000000000000) := mul_le_mul hprod1 hecE (ecoef_nonneg (by norm_num) (by norm_num) (2 + 1)) (by positivity)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [Nat.factorial] at hpowT hprod2 ⊢; linarith only [hpowT, hprod2]

end SignUnc.Swar
