module

public import SignUnc.SwarUpperBase
import SignUnc.SwarUpperSp_C_1

@[expose] public section

namespace SignUnc.Swar

open Finset BigOperators Real SignUnc SignUnc.Chk Ival.Ball

lemma allTriples_eq_C (y : ℝ) : gsum allTriples y = ((1082747501 : ℝ) / 140737488355328) * (gb (1 / 1024) 220 y + gbh (1 / 1024) 220 y) + ((SG0.spatial y + SG0.fourier y) + (SG1.spatial y + SG1.fourier y) + (SG2.spatial y + SG2.fourier y) + (SG3.spatial y + SG3.fourier y) + (SG4.spatial y + SG4.fourier y) + (SG5.spatial y + SG5.fourier y) + (SG6.spatial y + SG6.fourier y) + (SG7.spatial y + SG7.fourier y) + (SG8.spatial y + SG8.fourier y) + (SG9.spatial y + SG9.fourier y) + (SG10.spatial y + SG10.fourier y) + (SG11.spatial y + SG11.fourier y)) := by simp [allTriples, tailTriple, gsum, gsum_append', SGroup.gsum_eq, allGroups]; ring

private lemma sp_abs_le_of_ge {G : SGroup} {L1 smax ylo y e : ℝ}
    (ha : 0 ≤ G.aR) (hsm : ∀ k < G.len, G.sR k ≤ smax) (hsY : smax ≤ ylo) (hy : ylo ≤ y)
    (hL1 : ∑ k ∈ range G.len, |G.cR k| ≤ L1) (he : Real.exp (-π * G.aR * (ylo - smax) ^ 2) ≤ e) :
    |G.spatial y| ≤ 2 * L1 * e := by
  unfold SGroup.spatial gb
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ k ∈ range G.len, |G.cR k| * (2 * e) := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [abs_mul, abs_of_pos (by positivity : 0 < Real.exp _ + Real.exp _)]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hsk := hsm k (Finset.mem_range.mp hk)
        have hsk0 : 0 ≤ G.sR k := by unfold SGroup.sR; positivity
        have hpa : 0 ≤ π * G.aR := by positivity
        have e1 : Real.exp (-π * G.aR * (y - G.sR k) ^ 2) ≤ e := by
          refine (Real.exp_le_exp.mpr ?_).trans he
          have : (ylo - smax) ^ 2 ≤ (y - G.sR k) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
          nlinarith
        have e2 : Real.exp (-π * G.aR * (y + G.sR k) ^ 2) ≤ e := by
          refine (Real.exp_le_exp.mpr ?_).trans he
          have : (ylo - smax) ^ 2 ≤ (y + G.sR k) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
          nlinarith
        linarith
    _ = (∑ k ∈ range G.len, |G.cR k|) * (2 * e) := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := by
        have : 0 ≤ e := le_trans (Real.exp_nonneg _) he
        nlinarith

private lemma ft_abs_le_of_ge {G : SGroup} {L1 isq ylo y e : ℝ}
    (ha : 0 < G.aR) (hylo : 0 ≤ ylo) (hy : ylo ≤ y) (hL1 : ∑ k ∈ range G.len, |G.cR k| ≤ L1)
    (hsq : 2 / Real.sqrt G.aR ≤ isq) (he : Real.exp (-π * ylo ^ 2 / G.aR) ≤ e) :
    |G.fourier y| ≤ L1 * isq * e := by
  have h1 := G.fourier_abs_le y ha
  have h2 : Real.exp (-π * y ^ 2 / G.aR) ≤ e := by
    refine (Real.exp_le_exp.mpr ?_).trans he
    have hys : ylo ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hylo hy 2
    have : 0 ≤ π * G.aR⁻¹ := by positivity
    rw [div_eq_mul_inv, div_eq_mul_inv]; nlinarith
  have hnn1 : 0 ≤ ∑ k ∈ range G.len, |G.cR k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hnn2 : 0 ≤ 2 / Real.sqrt G.aR := by positivity
  have hnn3 : 0 ≤ Real.exp (-π * y ^ 2 / G.aR) := (Real.exp_pos _).le
  have hprod : 2 / Real.sqrt G.aR * Real.exp (-π * y ^ 2 / G.aR) ≤ isq * e := mul_le_mul hsq h2 hnn3 (hnn2.trans hsq)
  have := mul_le_mul hL1 hprod (mul_nonneg hnn2 hnn3) (hnn1.trans hL1)
  linarith

lemma sum_range_ite_lt_C (d k : ℕ) (f : ℕ → ℝ) (h : k ≤ d) :
    ∑ i ∈ range d, (if i < k then f i else 0) = ∑ i ∈ range k, f i := by
  rw [← Finset.sum_filter]
  exact Finset.sum_congr (by ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega) (fun _ _ => rfl)

lemma sp_om_C_0 {y : ℝ} (hy : ((4095 : ℝ) / 64) ≤ y) : |SG0.spatial y| ≤ 2 * ((5431637013527804 : ℝ) / 2 ^ 48) * ((1 : ℝ) / 100000000000000000000) :=
  sp_abs_le_of_ge (smax := 96 / 2) (by norm_num [SG0, SGroup.aR]) (fun k hk => by simp only [SG0, SGroup.sR, Nat.zero_add]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by dsimp [SG0] at hk; omega : k ≤ 96)) (by positivity)) (by norm_num) hy SG0_l1 (by convert exp_pi_le (by omega : 0 < 16384) (by positivity : 0 < 100000000000000000000) c_omSp_C_0 using 2 <;> first | (simp [SG0, SGroup.aR]; ring) | norm_num)
lemma sp_om_C_7 {y : ℝ} (hy : ((4095 : ℝ) / 64) ≤ y) : |SG7.spatial y| ≤ 2 * ((6895792773100338 : ℝ) / 2 ^ 48) * ((1 : ℝ) / 100000000000000000000) :=
  sp_abs_le_of_ge (smax := 240 / 4) (by norm_num [SG7, SGroup.aR]) (fun k hk => by simp only [SG7, SGroup.sR, Nat.zero_add]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by dsimp [SG7] at hk; omega : k ≤ 240)) (by positivity)) (by norm_num) hy SG7_l1 (by convert exp_pi_le (by omega : 0 < 128) (by positivity : 0 < 100000000000000000000) c_omSp_C_7 using 2 <;> first | (simp [SG7, SGroup.aR]; ring) | norm_num)
lemma sp_om_C_8 {y : ℝ} (hy : ((4095 : ℝ) / 64) ≤ y) : |SG8.spatial y| ≤ 2 * ((12269035980733486 : ℝ) / 2 ^ 48) * ((1 : ℝ) / 100000000000000000000) :=
  sp_abs_le_of_ge (smax := 192 / 8) (by norm_num [SG8, SGroup.aR]) (fun k hk => by simp only [SG8, SGroup.sR, Nat.zero_add]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by dsimp [SG8] at hk; omega : k ≤ 192)) (by positivity)) (by norm_num) hy SG8_l1 (by convert exp_pi_le (by omega : 0 < 64) (by positivity : 0 < 100000000000000000000) c_omSp_C_8 using 2 <;> first | (simp [SG8, SGroup.aR]; ring) | norm_num)
lemma sp_om_C_9 {y : ℝ} (hy : ((4095 : ℝ) / 64) ≤ y) : |SG9.spatial y| ≤ 2 * ((24472340655939479 : ℝ) / 2 ^ 48) * ((1 : ℝ) / 100000000000000000000) :=
  sp_abs_le_of_ge (smax := 160 / 16) (by norm_num [SG9, SGroup.aR]) (fun k hk => by simp only [SG9, SGroup.sR, Nat.zero_add]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by dsimp [SG9] at hk; omega : k ≤ 160)) (by positivity)) (by norm_num) hy SG9_l1 (by convert exp_pi_le (by omega : 0 < 32) (by positivity : 0 < 100000000000000000000) c_omSp_C_9 using 2 <;> first | (simp [SG9, SGroup.aR]; ring) | norm_num)
lemma sp_om_C_10 {y : ℝ} (hy : ((4095 : ℝ) / 64) ≤ y) : |SG10.spatial y| ≤ 2 * ((11718976800416402 : ℝ) / 2 ^ 48) * ((1 : ℝ) / 100000000000000000000) :=
  sp_abs_le_of_ge (smax := 96 / 32) (by norm_num [SG10, SGroup.aR]) (fun k hk => by simp only [SG10, SGroup.sR, Nat.zero_add]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by dsimp [SG10] at hk; omega : k ≤ 96)) (by positivity)) (by norm_num) hy SG10_l1 (by convert exp_pi_le (by omega : 0 < 16) (by positivity : 0 < 100000000000000000000) c_omSp_C_10 using 2 <;> first | (simp [SG10, SGroup.aR]; ring) | norm_num)
lemma sp_om_C_11 {y : ℝ} (hy : ((4095 : ℝ) / 64) ≤ y) : |SG11.spatial y| ≤ 2 * ((8629824051435399 : ℝ) / 2 ^ 48) * ((1 : ℝ) / 100000000000000000000) :=
  sp_abs_le_of_ge (smax := 96 / 64) (by norm_num [SG11, SGroup.aR]) (fun k hk => by simp only [SG11, SGroup.sR, Nat.zero_add]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by dsimp [SG11] at hk; omega : k ≤ 96)) (by positivity)) (by norm_num) hy SG11_l1 (by convert exp_pi_le (by omega : 0 < 8) (by positivity : 0 < 100000000000000000000) c_omSp_C_11 using 2 <;> first | (simp [SG11, SGroup.aR]; ring) | norm_num)
lemma sp_post_C_1 {y : ℝ} (hy : ((5631 : ℝ) / 64) ≤ y) : |SG1.spatial y| ≤ 2 * ((7974350949178439 : ℝ) / 2 ^ 48) * ((1 : ℝ) / 100000000000000000000) :=
  sp_abs_le_of_ge (smax := 160 / 2) (by norm_num [SG1, SGroup.aR]) (fun k hk => by simp only [SG1, SGroup.sR, Nat.zero_add]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by dsimp [SG1] at hk; omega : k ≤ 160)) (by positivity)) (by norm_num) hy SG1_l1 (by convert exp_pi_le (by omega : 0 < 8192) (by positivity : 0 < 100000000000000000000) c_sp_C_1_post using 2 <;> first | (simp [SG1, SGroup.aR]; ring) | norm_num)
lemma sp_post_C_2 {y : ℝ} (hy : ((14335 : ℝ) / 64) ≤ y) : |SG2.spatial y| ≤ 2 * ((26405451242150131 : ℝ) / 2 ^ 48) * ((1 : ℝ) / 100000000000000000000) :=
  sp_abs_le_of_ge (smax := 880 / 4) (by norm_num [SG2, SGroup.aR]) (fun k hk => by simp only [SG2, SGroup.sR, Nat.zero_add]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by dsimp [SG2] at hk; omega : k ≤ 880)) (by positivity)) (by norm_num) hy SG2_l1 (by convert exp_pi_le (by omega : 0 < 4096) (by positivity : 0 < 100000000000000000000) c_sp_C_2_post using 2 <;> first | (simp [SG2, SGroup.aR]; ring) | norm_num)
lemma sp_post_C_3 {y : ℝ} (hy : ((14335 : ℝ) / 64) ≤ y) : |SG3.spatial y| ≤ 2 * ((41201349567284297 : ℝ) / 2 ^ 48) * ((1 : ℝ) / 100000000000000000000) :=
  sp_abs_le_of_ge (smax := 880 / 4) (by norm_num [SG3, SGroup.aR]) (fun k hk => by simp only [SG3, SGroup.sR, Nat.zero_add]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by dsimp [SG3] at hk; omega : k ≤ 880)) (by positivity)) (by norm_num) hy SG3_l1 (by convert exp_pi_le (by omega : 0 < 2048) (by positivity : 0 < 100000000000000000000) c_sp_C_3_post using 2 <;> first | (simp [SG3, SGroup.aR]; ring) | norm_num)
lemma sp_post_C_4 {y : ℝ} (hy : ((14335 : ℝ) / 64) ≤ y) : |SG4.spatial y| ≤ 2 * ((37590165493996214 : ℝ) / 2 ^ 48) * ((1 : ℝ) / 100000000000000000000) :=
  sp_abs_le_of_ge (smax := 880 / 4) (by norm_num [SG4, SGroup.aR]) (fun k hk => by simp only [SG4, SGroup.sR, Nat.zero_add]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by dsimp [SG4] at hk; omega : k ≤ 880)) (by positivity)) (by norm_num) hy SG4_l1 (by convert exp_pi_le (by omega : 0 < 1024) (by positivity : 0 < 100000000000000000000) c_sp_C_4_post using 2 <;> first | (simp [SG4, SGroup.aR]; ring) | norm_num)
lemma sp_post_C_5 {y : ℝ} (hy : ((14335 : ℝ) / 64) ≤ y) : |SG5.spatial y| ≤ 2 * ((86098792366765640 : ℝ) / 2 ^ 48) * ((1 : ℝ) / 100000000000000000000) :=
  sp_abs_le_of_ge (smax := 880 / 4) (by norm_num [SG5, SGroup.aR]) (fun k hk => by simp only [SG5, SGroup.sR, Nat.zero_add]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by dsimp [SG5] at hk; omega : k ≤ 880)) (by positivity)) (by norm_num) hy SG5_l1 (by convert exp_pi_le (by omega : 0 < 512) (by positivity : 0 < 100000000000000000000) c_sp_C_5_post using 2 <;> first | (simp [SG5, SGroup.aR]; ring) | norm_num)
lemma sp_post_C_6 {y : ℝ} (hy : ((14335 : ℝ) / 64) ≤ y) : |SG6.spatial y| ≤ 2 * ((17291312328569588 : ℝ) / 2 ^ 48) * ((1 : ℝ) / 100000000000000000000) :=
  sp_abs_le_of_ge (smax := 880 / 4) (by norm_num [SG6, SGroup.aR]) (fun k hk => by simp only [SG6, SGroup.sR, Nat.zero_add]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by dsimp [SG6] at hk; omega : k ≤ 880)) (by positivity)) (by norm_num) hy SG6_l1 (by convert exp_pi_le (by omega : 0 < 256) (by positivity : 0 < 100000000000000000000) c_sp_C_6_post using 2 <;> first | (simp [SG6, SGroup.aR]; ring) | norm_num)
lemma ft_om_C_0 {y : ℝ} (hy : ((4095 : ℝ) / 64) ≤ y) : |SG0.fourier y| ≤ ((5431637013527804 : ℝ) / 2 ^ 48) * ((73786976294838206464 + 1 : ℝ) / 2 ^ 64) * ((1 : ℝ) / 100000000000000000000) :=
  ft_abs_le_of_ge (by norm_num [SG0, SGroup.aR]) (by norm_num) hy SG0_l1 (by have := isq_0_near; rw [abs_le] at this; linarith) (by convert exp_pi_le (by omega : 0 < 1024) (by positivity : 0 < 100000000000000000000) c_omFt_C_0 using 2 <;> first | (simp [SG0, SGroup.aR]; ring) | norm_num)
lemma ft_om_C_1 {y : ℝ} (hy : ((4095 : ℝ) / 64) ≤ y) : |SG1.fourier y| ≤ ((7974350949178439 : ℝ) / 2 ^ 48) * ((52175271301331128849 + 1 : ℝ) / 2 ^ 64) * ((1 : ℝ) / 100000000000000000000) :=
  ft_abs_le_of_ge (by norm_num [SG1, SGroup.aR]) (by norm_num) hy SG1_l1 (by have := isq_1_near; rw [abs_le] at this; linarith) (by convert exp_pi_le (by omega : 0 < 2048) (by positivity : 0 < 100000000000000000000) c_omFt_C_1 using 2 <;> first | (simp [SG1, SGroup.aR]; ring) | norm_num)
lemma ft_om_C_2 {y : ℝ} (hy : ((4095 : ℝ) / 64) ≤ y) : |SG2.fourier y| ≤ ((26405451242150131 : ℝ) / 2 ^ 48) * ((36893488147419103232 + 1 : ℝ) / 2 ^ 64) * ((1 : ℝ) / 100000000000000000000) :=
  ft_abs_le_of_ge (by norm_num [SG2, SGroup.aR]) (by norm_num) hy SG2_l1 (by have := isq_2_near; rw [abs_le] at this; linarith) (by convert exp_pi_le (by omega : 0 < 4096) (by positivity : 0 < 100000000000000000000) c_omFt_C_2 using 2 <;> first | (simp [SG2, SGroup.aR]; ring) | norm_num)
lemma ft_om_C_3 {y : ℝ} (hy : ((4095 : ℝ) / 64) ≤ y) : |SG3.fourier y| ≤ ((41201349567284297 : ℝ) / 2 ^ 48) * ((26087635650665564425 + 1 : ℝ) / 2 ^ 64) * ((1 : ℝ) / 100000000000000000000) :=
  ft_abs_le_of_ge (by norm_num [SG3, SGroup.aR]) (by norm_num) hy SG3_l1 (by have := isq_3_near; rw [abs_le] at this; linarith) (by convert exp_pi_le (by omega : 0 < 8192) (by positivity : 0 < 100000000000000000000) c_omFt_C_3 using 2 <;> first | (simp [SG3, SGroup.aR]; ring) | norm_num)
lemma ft_om_C_4 {y : ℝ} (hy : ((4095 : ℝ) / 64) ≤ y) : |SG4.fourier y| ≤ ((37590165493996214 : ℝ) / 2 ^ 48) * ((18446744073709551616 + 1 : ℝ) / 2 ^ 64) * ((1 : ℝ) / 100000000000000000000) :=
  ft_abs_le_of_ge (by norm_num [SG4, SGroup.aR]) (by norm_num) hy SG4_l1 (by have := isq_4_near; rw [abs_le] at this; linarith) (by convert exp_pi_le (by omega : 0 < 16384) (by positivity : 0 < 100000000000000000000) c_omFt_C_4 using 2 <;> first | (simp [SG4, SGroup.aR]; ring) | norm_num)
lemma ft_om_C_5 {y : ℝ} (hy : ((4095 : ℝ) / 64) ≤ y) : |SG5.fourier y| ≤ ((86098792366765640 : ℝ) / 2 ^ 48) * ((13043817825332782212 + 1 : ℝ) / 2 ^ 64) * ((1 : ℝ) / 100000000000000000000) :=
  ft_abs_le_of_ge (by norm_num [SG5, SGroup.aR]) (by norm_num) hy SG5_l1 (by have := isq_5_near; rw [abs_le] at this; linarith) (by convert exp_pi_le (by omega : 0 < 32768) (by positivity : 0 < 100000000000000000000) c_omFt_C_5 using 2 <;> first | (simp [SG5, SGroup.aR]; ring) | norm_num)
lemma ft_om_C_6 {y : ℝ} (hy : ((4095 : ℝ) / 64) ≤ y) : |SG6.fourier y| ≤ ((17291312328569588 : ℝ) / 2 ^ 48) * ((9223372036854775808 + 1 : ℝ) / 2 ^ 64) * ((1 : ℝ) / 100000000000000000000) :=
  ft_abs_le_of_ge (by norm_num [SG6, SGroup.aR]) (by norm_num) hy SG6_l1 (by have := isq_6_near; rw [abs_le] at this; linarith) (by convert exp_pi_le (by omega : 0 < 65536) (by positivity : 0 < 100000000000000000000) c_omFt_C_6 using 2 <;> first | (simp [SG6, SGroup.aR]; ring) | norm_num)
lemma ft_om_C_7 {y : ℝ} (hy : ((4095 : ℝ) / 64) ≤ y) : |SG7.fourier y| ≤ ((6895792773100338 : ℝ) / 2 ^ 48) * ((6521908912666391106 + 1 : ℝ) / 2 ^ 64) * ((1 : ℝ) / 100000000000000000000) :=
  ft_abs_le_of_ge (by norm_num [SG7, SGroup.aR]) (by norm_num) hy SG7_l1 (by have := isq_7_near; rw [abs_le] at this; linarith) (by convert exp_pi_le (by omega : 0 < 131072) (by positivity : 0 < 100000000000000000000) c_omFt_C_7 using 2 <;> first | (simp [SG7, SGroup.aR]; ring) | norm_num)
lemma ft_om_C_8 {y : ℝ} (hy : ((4095 : ℝ) / 64) ≤ y) : |SG8.fourier y| ≤ ((12269035980733486 : ℝ) / 2 ^ 48) * ((4611686018427387904 + 1 : ℝ) / 2 ^ 64) * ((1 : ℝ) / 100000000000000000000) :=
  ft_abs_le_of_ge (by norm_num [SG8, SGroup.aR]) (by norm_num) hy SG8_l1 (by have := isq_8_near; rw [abs_le] at this; linarith) (by convert exp_pi_le (by omega : 0 < 262144) (by positivity : 0 < 100000000000000000000) c_omFt_C_8 using 2 <;> first | (simp [SG8, SGroup.aR]; ring) | norm_num)
lemma ft_om_C_9 {y : ℝ} (hy : ((4095 : ℝ) / 64) ≤ y) : |SG9.fourier y| ≤ ((24472340655939479 : ℝ) / 2 ^ 48) * ((3260954456333195553 + 1 : ℝ) / 2 ^ 64) * ((1 : ℝ) / 100000000000000000000) :=
  ft_abs_le_of_ge (by norm_num [SG9, SGroup.aR]) (by norm_num) hy SG9_l1 (by have := isq_9_near; rw [abs_le] at this; linarith) (by convert exp_pi_le (by omega : 0 < 524288) (by positivity : 0 < 100000000000000000000) c_omFt_C_9 using 2 <;> first | (simp [SG9, SGroup.aR]; ring) | norm_num)
lemma ft_om_C_10 {y : ℝ} (hy : ((4095 : ℝ) / 64) ≤ y) : |SG10.fourier y| ≤ ((11718976800416402 : ℝ) / 2 ^ 48) * ((2305843009213693952 + 1 : ℝ) / 2 ^ 64) * ((1 : ℝ) / 100000000000000000000) :=
  ft_abs_le_of_ge (by norm_num [SG10, SGroup.aR]) (by norm_num) hy SG10_l1 (by have := isq_10_near; rw [abs_le] at this; linarith) (by convert exp_pi_le (by omega : 0 < 1048576) (by positivity : 0 < 100000000000000000000) c_omFt_C_10 using 2 <;> first | (simp [SG10, SGroup.aR]; ring) | norm_num)
lemma ft_om_C_11 {y : ℝ} (hy : ((4095 : ℝ) / 64) ≤ y) : |SG11.fourier y| ≤ ((8629824051435399 : ℝ) / 2 ^ 48) * ((1630477228166597777 + 1 : ℝ) / 2 ^ 64) * ((61559 : ℝ) / 2500000000000000) :=
  ft_abs_le_of_ge (by norm_num [SG11, SGroup.aR]) (by norm_num) hy SG11_l1 (by have := isq_11_near; rw [abs_le] at this; linarith) (by convert exp_pi_le (by omega : 0 < 2097152) (by positivity : 0 < 2500000000000000) c_omFt_C_11 using 2; simp [SG11, SGroup.aR]; ring)

end SignUnc.Swar
