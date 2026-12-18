module

public import SignUnc.SwarAssemble
public import SUCert.SwarData
public import SUCert.SwarConsts
public import SUCert.SwarBase
public import SUCert.SwarChirp_512
public import SUCert.SwarChirp_1024
public import SUCert.SwarChirp_2048
public import SUCert.SwarChirp_4096
public import SUCert.SwarChirp_8192
public import SUCert.SwarChirp_16384
public import SUCert.SwarChirp_32768

@[expose] public section

namespace SignUnc.Swar

open Finset BigOperators Real Complex SignUnc SignUnc.Chk Ival.Ball


lemma cb_lane {W B n X : ℕ} (hW : 0 < W) (hn : n < 2 ^ 64) (h : checkBound W B n X = true) :
    ∀ k, lane W X k < 2 ^ B := by
  obtain ⟨hlt, hbd⟩ := checkBound_sound hW hn h
  intro k
  by_cases hk : k < n
  · exact hbd k hk
  · rw [lane_of_lt_pow hlt (by omega)]; positivity

lemma cb_laneInt_abs {W B n Xp Xm : ℕ} (hW : 0 < W) (hn : n < 2 ^ 64)
    (hp : checkBound W B n Xp = true) (hm : checkBound W B n Xm = true) (k : ℕ) :
    |(laneInt W Xp Xm k : ℝ)| ≤ (2 : ℝ) ^ B := by
  have h1 : (lane W Xp k : ℝ) < (2 : ℝ) ^ B := by exact_mod_cast cb_lane hW hn hp k
  have h2 : (lane W Xm k : ℝ) < (2 : ℝ) ^ B := by exact_mod_cast cb_lane hW hn hm k
  unfold laneInt; push_cast; rw [abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (lane W Xp k), Nat.cast_nonneg (α := ℝ) (lane W Xm k)]

lemma pi_mul_mem (num : ℤ) (den : ℕ) (hd : 0 < den) :
    Ival.Ball.mem 80 (π * ((num : ℝ) / den))
      (Ival.Ball.divNat den (Ival.Ball.mulInt num (Ival.Ball.piB 80))) := by
  rw [← mul_div_assoc, mul_comm π (num : ℝ)]
  exact mem_divNat hd (mem_mulInt num (mem_piB 80))

lemma pi_mul_near {num mv : ℤ} {den r : ℕ} (hd : 0 < den)
    (h : ballNear64 mv r (some (Ival.Ball.divNat den (Ival.Ball.mulInt num (Ival.Ball.piB 80)))) = true) :
    |(mv : ℝ) / 2 ^ 64 - π * ((num : ℝ) / den)| ≤ (r : ℝ) / 2 ^ 64 :=
  ballNear64_sound (fun _ hv => by cases hv; exact pi_mul_mem num den hd) h

lemma exp_pi_near {num mv : ℤ} {den r : ℕ} (hd : 0 < den)
    (h : ballNear64 mv r (Ival.Ball.expB' 80 28 (Ival.Ball.divNat den (Ival.Ball.mulInt num (Ival.Ball.piB 80)))) = true) :
    |(mv : ℝ) / 2 ^ 64 - Real.exp (π * ((num : ℝ) / den))| ≤ (r : ℝ) / 2 ^ 64 :=
  ballNear64_sound (fun _ hv => mem_expB' (pi_mul_mem num den hd) hv) h

lemma exp_pi_le {num en : ℤ} {den ed : ℕ} (hd : 0 < den) (hed : 0 < ed)
    (h : ballLeRat en ed (Ival.Ball.expB' 80 28 (Ival.Ball.divNat den (Ival.Ball.mulInt num (Ival.Ball.piB 80)))) = true) :
    Real.exp (π * ((num : ℝ) / den)) ≤ (en : ℝ) / ed :=
  ballLeRat_sound hed (fun _ hv => mem_expB' (pi_mul_mem num den hd) hv) h

lemma cs_pi_near' {num mr mi : ℤ} {den r : ℕ} {c s : Ival.Ball} (hd : 0 < den)
    (hcs : Ival.Ball.cosSinSmall 80 28 (Ival.Ball.divNat den (Ival.Ball.mulInt num (Ival.Ball.piB 80))) = some (c, s))
    (hc : ballNear64 mr r (some c) = true) (hs : ballNear64 mi r (some s) = true) :
    |(mr : ℝ) / 2 ^ 64 - Real.cos (π * ((num : ℝ) / den))| ≤ (r : ℝ) / 2 ^ 64 ∧
    |(mi : ℝ) / 2 ^ 64 - Real.sin (π * ((num : ℝ) / den))| ≤ (r : ℝ) / 2 ^ 64 := by
  have hmem := mem_cosSinSmall (pi_mul_mem num den hd) hcs
  exact ⟨ballNear64_sound (fun _ hv => by cases hv; exact hmem.1) hc,
         ballNear64_sound (fun _ hv => by cases hv; exact hmem.2) hs⟩

def ecoefRatAux (A B : ℚ) : ℕ → ℕ → ℚ → ℚ → ℚ
  | 0, _, e0, _ => e0
  | n + 1, k, e0, e1 => ecoefRatAux A B n (k + 1) e1 ((A * e1 + 2 * B * e0) / (k + 2 : ℚ))

def ecoefRat (A B : ℚ) (n : ℕ) : ℚ := ecoefRatAux A B n 0 1 A

lemma ecoefRatAux_spec (A B : ℚ) :
    ∀ (n k : ℕ) (e0 e1 : ℚ),
      (e0 : ℝ) = ecoef (A : ℝ) (B : ℝ) k →
      (e1 : ℝ) = ecoef (A : ℝ) (B : ℝ) (k + 1) →
      (ecoefRatAux A B n k e0 e1 : ℝ) = ecoef (A : ℝ) (B : ℝ) (k + n)
  | 0, k, e0, _, h0, _ => by simpa [ecoefRatAux] using h0
  | n + 1, k, e0, e1, h0, h1 => by
    simp only [ecoefRatAux]
    have h2 : (((A * e1 + 2 * B * e0) / (k + 2 : ℚ) : ℚ) : ℝ) = ecoef (A : ℝ) (B : ℝ) (k + 2) := by
      rw [ecoef_succ_succ, ← h0, ← h1]; push_cast; ring
    have ih := ecoefRatAux_spec A B n (k + 1) e1 _ h1 h2
    rwa [show k + 1 + n = k + (n + 1) by omega] at ih

lemma ecoef_le_of_rat (A B R : ℚ) (n : ℕ) (h : decide (ecoefRat A B n ≤ R) = true) :
    ecoef (A : ℝ) (B : ℝ) n ≤ (R : ℝ) := by
  have he := ecoefRatAux_spec A B n 0 1 A (by simp) (by simp)
  rw [Nat.zero_add] at he
  unfold ecoefRat at h; rw [decide_eq_true_eq] at h
  rw [← he]; exact_mod_cast h

lemma pi_bounds : (3141592 : ℝ) / 1000000 ≤ π ∧ π ≤ (3141593 : ℝ) / 1000000 :=
  ⟨by linarith [Real.pi_gt_d6], by linarith [Real.pi_lt_d6]⟩

lemma SGroup.l1_le {G : SGroup} {L : ℕ} (h : sumAbsStream 80 (laneMask 80) G.len G.cp G.cm 0 = L) :
    ∑ k ∈ range G.len, |G.cR k| ≤ (L : ℝ) / 2 ^ 48 := by
  unfold SGroup.cR
  simp only [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 48), ← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [← h]; exact sum_abs_laneInt_le 80 G.len G.cp G.cm

lemma abs_exact_le_of_cb {W B n xp xm k : ℕ} {x δ : ℝ}
    (hW : 0 < W) (hn : n < 2 ^ 64)
    (hp : checkBound W B n xp = true) (hm : checkBound W B n xm = true)
    (herr : |(laneInt W xp xm k : ℝ) / 2 ^ 64 - x| ≤ δ) :
    |x| ≤ (2 : ℝ) ^ B / 2 ^ 64 + δ := by
  have hb := cb_laneInt_abs hW hn hp hm k
  have h1 : |(laneInt W xp xm k : ℝ) / 2 ^ 64| ≤ (2 : ℝ) ^ B / 2 ^ 64 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]; exact div_le_div_of_nonneg_right hb (by positivity)
  linarith [abs_sub_abs_le_abs_sub x ((laneInt W xp xm k : ℝ) / 2 ^ 64), abs_sub_comm x ((laneInt W xp xm k : ℝ) / 2 ^ 64)]


def SG0 : SGroup := ⟨1, 4, 0, 2, 97, g0_cp, g0_cm⟩
lemma SG0_l1 : ∑ k ∈ range SG0.len, |SG0.cR k| ≤ (5431637013527804 : ℝ) / 2 ^ 48 := SG0.l1_le g0_l1_eq
def SG1 : SGroup := ⟨1, 2, 0, 2, 161, g1_cp, g1_cm⟩
lemma SG1_l1 : ∑ k ∈ range SG1.len, |SG1.cR k| ≤ (7974350949178439 : ℝ) / 2 ^ 48 := SG1.l1_le g1_l1_eq
def SG2 : SGroup := ⟨1, 1, 0, 4, 881, g2_cp, g2_cm⟩
lemma SG2_l1 : ∑ k ∈ range SG2.len, |SG2.cR k| ≤ (26405451242150131 : ℝ) / 2 ^ 48 := SG2.l1_le g2_l1_eq
def SG3 : SGroup := ⟨2, 1, 0, 4, 881, g3_cp, g3_cm⟩
lemma SG3_l1 : ∑ k ∈ range SG3.len, |SG3.cR k| ≤ (41201349567284297 : ℝ) / 2 ^ 48 := SG3.l1_le g3_l1_eq
def SG4 : SGroup := ⟨4, 1, 0, 4, 881, g4_cp, g4_cm⟩
lemma SG4_l1 : ∑ k ∈ range SG4.len, |SG4.cR k| ≤ (37590165493996214 : ℝ) / 2 ^ 48 := SG4.l1_le g4_l1_eq
def SG5 : SGroup := ⟨8, 1, 0, 4, 881, g5_cp, g5_cm⟩
lemma SG5_l1 : ∑ k ∈ range SG5.len, |SG5.cR k| ≤ (86098792366765640 : ℝ) / 2 ^ 48 := SG5.l1_le g5_l1_eq
def SG6 : SGroup := ⟨16, 1, 0, 4, 881, g6_cp, g6_cm⟩
lemma SG6_l1 : ∑ k ∈ range SG6.len, |SG6.cR k| ≤ (17291312328569588 : ℝ) / 2 ^ 48 := SG6.l1_le g6_l1_eq
def SG7 : SGroup := ⟨32, 1, 0, 4, 241, g7_cp, g7_cm⟩
lemma SG7_l1 : ∑ k ∈ range SG7.len, |SG7.cR k| ≤ (6895792773100338 : ℝ) / 2 ^ 48 := SG7.l1_le g7_l1_eq
def SG8 : SGroup := ⟨64, 1, 0, 8, 193, g8_cp, g8_cm⟩
lemma SG8_l1 : ∑ k ∈ range SG8.len, |SG8.cR k| ≤ (12269035980733486 : ℝ) / 2 ^ 48 := SG8.l1_le g8_l1_eq
def SG9 : SGroup := ⟨128, 1, 0, 16, 161, g9_cp, g9_cm⟩
lemma SG9_l1 : ∑ k ∈ range SG9.len, |SG9.cR k| ≤ (24472340655939479 : ℝ) / 2 ^ 48 := SG9.l1_le g9_l1_eq
def SG10 : SGroup := ⟨256, 1, 0, 32, 97, g10_cp, g10_cm⟩
lemma SG10_l1 : ∑ k ∈ range SG10.len, |SG10.cR k| ≤ (11718976800416402 : ℝ) / 2 ^ 48 := SG10.l1_le g10_l1_eq
def SG11 : SGroup := ⟨512, 1, 0, 64, 97, g11_cp, g11_cm⟩
lemma SG11_l1 : ∑ k ∈ range SG11.len, |SG11.cR k| ≤ (8629824051435399 : ℝ) / 2 ^ 48 := SG11.l1_le g11_l1_eq
def allGroups : List SGroup := [SG0, SG1, SG2, SG3, SG4, SG5, SG6, SG7, SG8, SG9, SG10, SG11]
noncomputable def tailTriple : ℝ × ℝ × ℝ := ((1 : ℝ) / 1024, 220, (1082747501 : ℝ) / 140737488355328)
noncomputable def allTriples : List (ℝ × ℝ × ℝ) := tailTriple :: allGroups.flatMap SGroup.toTriples

lemma allTriples_pos : ∀ p ∈ allTriples, 0 < p.1 := by
  intro p hp
  simp only [allTriples, List.mem_cons, List.mem_flatMap, allGroups, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | ⟨G, hG, hpG⟩
  · simp [tailTriple]
  · unfold SGroup.toTriples at hpG; rcases List.mem_map.mp hpG with ⟨k, _, rfl⟩
    rcases hG with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [SG0, SG1, SG2, SG3, SG4, SG5, SG6, SG7, SG8, SG9, SG10, SG11, SGroup.aR]

lemma isq_0_near : |(73786976294838206464 : ℝ) / 2 ^ 64 - 2 / Real.sqrt SG0.aR| ≤ (1 : ℝ) / 2 ^ 64 := by
  have ha : 0 < SG0.aR := by norm_num [SG0, SGroup.aR]
  simpa using two_div_sqrt_mem (n := 73786976294838206464) (r := 1) (P := 64) ha (by norm_num [SG0, SGroup.aR]) (by norm_num [SG0, SGroup.aR]) (by omega)
lemma isq_1_near : |(52175271301331128849 : ℝ) / 2 ^ 64 - 2 / Real.sqrt SG1.aR| ≤ (1 : ℝ) / 2 ^ 64 := by
  have ha : 0 < SG1.aR := by norm_num [SG1, SGroup.aR]
  simpa using two_div_sqrt_mem (n := 52175271301331128849) (r := 1) (P := 64) ha (by norm_num [SG1, SGroup.aR]) (by norm_num [SG1, SGroup.aR]) (by omega)
lemma isq_2_near : |(36893488147419103232 : ℝ) / 2 ^ 64 - 2 / Real.sqrt SG2.aR| ≤ (1 : ℝ) / 2 ^ 64 := by
  have ha : 0 < SG2.aR := by norm_num [SG2, SGroup.aR]
  simpa using two_div_sqrt_mem (n := 36893488147419103232) (r := 1) (P := 64) ha (by norm_num [SG2, SGroup.aR]) (by norm_num [SG2, SGroup.aR]) (by omega)
lemma isq_3_near : |(26087635650665564425 : ℝ) / 2 ^ 64 - 2 / Real.sqrt SG3.aR| ≤ (1 : ℝ) / 2 ^ 64 := by
  have ha : 0 < SG3.aR := by norm_num [SG3, SGroup.aR]
  simpa using two_div_sqrt_mem (n := 26087635650665564425) (r := 1) (P := 64) ha (by norm_num [SG3, SGroup.aR]) (by norm_num [SG3, SGroup.aR]) (by omega)
lemma isq_4_near : |(18446744073709551616 : ℝ) / 2 ^ 64 - 2 / Real.sqrt SG4.aR| ≤ (1 : ℝ) / 2 ^ 64 := by
  have ha : 0 < SG4.aR := by norm_num [SG4, SGroup.aR]
  simpa using two_div_sqrt_mem (n := 18446744073709551616) (r := 1) (P := 64) ha (by norm_num [SG4, SGroup.aR]) (by norm_num [SG4, SGroup.aR]) (by omega)
lemma isq_5_near : |(13043817825332782212 : ℝ) / 2 ^ 64 - 2 / Real.sqrt SG5.aR| ≤ (1 : ℝ) / 2 ^ 64 := by
  have ha : 0 < SG5.aR := by norm_num [SG5, SGroup.aR]
  simpa using two_div_sqrt_mem (n := 13043817825332782212) (r := 1) (P := 64) ha (by norm_num [SG5, SGroup.aR]) (by norm_num [SG5, SGroup.aR]) (by omega)
lemma isq_6_near : |(9223372036854775808 : ℝ) / 2 ^ 64 - 2 / Real.sqrt SG6.aR| ≤ (1 : ℝ) / 2 ^ 64 := by
  have ha : 0 < SG6.aR := by norm_num [SG6, SGroup.aR]
  simpa using two_div_sqrt_mem (n := 9223372036854775808) (r := 1) (P := 64) ha (by norm_num [SG6, SGroup.aR]) (by norm_num [SG6, SGroup.aR]) (by omega)
lemma isq_7_near : |(6521908912666391106 : ℝ) / 2 ^ 64 - 2 / Real.sqrt SG7.aR| ≤ (1 : ℝ) / 2 ^ 64 := by
  have ha : 0 < SG7.aR := by norm_num [SG7, SGroup.aR]
  simpa using two_div_sqrt_mem (n := 6521908912666391106) (r := 1) (P := 64) ha (by norm_num [SG7, SGroup.aR]) (by norm_num [SG7, SGroup.aR]) (by omega)
lemma isq_8_near : |(4611686018427387904 : ℝ) / 2 ^ 64 - 2 / Real.sqrt SG8.aR| ≤ (1 : ℝ) / 2 ^ 64 := by
  have ha : 0 < SG8.aR := by norm_num [SG8, SGroup.aR]
  simpa using two_div_sqrt_mem (n := 4611686018427387904) (r := 1) (P := 64) ha (by norm_num [SG8, SGroup.aR]) (by norm_num [SG8, SGroup.aR]) (by omega)
lemma isq_9_near : |(3260954456333195553 : ℝ) / 2 ^ 64 - 2 / Real.sqrt SG9.aR| ≤ (1 : ℝ) / 2 ^ 64 := by
  have ha : 0 < SG9.aR := by norm_num [SG9, SGroup.aR]
  simpa using two_div_sqrt_mem (n := 3260954456333195553) (r := 1) (P := 64) ha (by norm_num [SG9, SGroup.aR]) (by norm_num [SG9, SGroup.aR]) (by omega)
lemma isq_10_near : |(2305843009213693952 : ℝ) / 2 ^ 64 - 2 / Real.sqrt SG10.aR| ≤ (1 : ℝ) / 2 ^ 64 := by
  have ha : 0 < SG10.aR := by norm_num [SG10, SGroup.aR]
  simpa using two_div_sqrt_mem (n := 2305843009213693952) (r := 1) (P := 64) ha (by norm_num [SG10, SGroup.aR]) (by norm_num [SG10, SGroup.aR]) (by omega)
lemma isq_11_near : |(1630477228166597777 : ℝ) / 2 ^ 64 - 2 / Real.sqrt SG11.aR| ≤ (1 : ℝ) / 2 ^ 64 := by
  have ha : 0 < SG11.aR := by norm_num [SG11, SGroup.aR]
  simpa using two_div_sqrt_mem (n := 1630477228166597777) (r := 1) (P := 64) ha (by norm_num [SG11, SGroup.aR]) (by norm_num [SG11, SGroup.aR]) (by omega)


lemma ch512_sound : ∀ j ≤ 512, ‖laneC 80 64 ch512_crp ch512_crm ch512_cip ch512_cim j - Complex.exp (π * I * ((j : ℂ) ^ 2) / 512)‖ ≤ ((3869131 : ℝ) / 2000000000000000000) := by
  have hd0 := by
    have hc := c_ch512_d0
    cases hcs : Ival.Ball.cosSinSmall 80 28 (Ival.Ball.divNat 512 (Ival.Ball.mulInt 1 (Ival.Ball.piB 80))) with
    | none => rw [hcs] at hc; cases hc
    | some p => rcases p with ⟨c, s⟩; rw [hcs] at hc; simp only [Bool.and_eq_true] at hc; exact cs_pi_near' (by omega) hcs hc.1 hc.2
  have hw := by
    have hc := c_ch512_w
    cases hcs : Ival.Ball.cosSinSmall 80 28 (Ival.Ball.divNat 512 (Ival.Ball.mulInt 2 (Ival.Ball.piB 80))) with
    | none => rw [hcs] at hc; cases hc
    | some p => rcases p with ⟨c, s⟩; rw [hcs] at hc; simp only [Bool.and_eq_true] at hc; exact cs_pi_near' (by omega) hcs hc.1 hc.2
  have hc0_eq := ch512_c0; simp only [Bool.and_eq_true, beq_iff_eq] at hc0_eq
  have hd0_eq := ch512_d0_eq; simp only [Bool.and_eq_true, beq_iff_eq] at hd0_eq
  have hdw := checkCScaleConstW_of_forall 80 80 18445355067807029948 0 226369926147403917 0 64 36893488147419103232 512 _ _ _ _ _ _ _ _ (fun j hj => by simpa using checkCScaleConstChk_sound 256 80 80 18445355067807029948 0 226369926147403917 0 64 36893488147419103232 2 0 512 _ _ _ _ _ _ _ _ ch512_d_rec j (by omega) (by omega))
  have hcw := checkCMulStreamW_of_forall 80 80 80 64 36893488147419103232 512 _ _ _ _ _ _ _ _ _ _ _ _ (fun j hj => by simpa using checkCMulChk_sound 256 80 80 80 64 36893488147419103232 2 0 512 _ _ _ _ _ _ _ _ _ _ _ _ ch512_c_rec j (by omega) (by omega))
  have hc0_n : ‖laneC 80 64 ch512_crp ch512_crm ch512_cip ch512_cim 0 - 1‖ ≤ (32 : ℝ) / 2 ^ 64 := by
    have : laneC 80 64 ch512_crp ch512_crm ch512_cip ch512_cim 0 = 1 := by unfold laneC laneInt; rw [hc0_eq.1.1.1, hc0_eq.1.1.2, hc0_eq.1.2, hc0_eq.2]; norm_num
    rw [this, sub_self, norm_zero]; positivity
  have hd0_m : ‖laneC 80 64 ch512_drp ch512_drm ch512_dip ch512_dim 0 - Complex.exp (π * I / 512)‖ ≤ (32 : ℝ) / 2 ^ 64 := by
    have h1 := norm_sub_cexp_of_cos_sin (P := 64) (cp := 18446396818965434987) (cm := 0) (sp := 113187093788755730) (sm := 0) (by simpa using hd0.1) (by simpa using hd0.2)
    rw [show ((π * ((512 : ℝ)⁻¹) : ℝ) : ℂ) * I = π * I / 512 by push_cast; ring] at h1
    have h2 : laneC 80 64 ch512_drp ch512_drm ch512_dip ch512_dim 0 = (((((18446396818965434987 : ℤ) - 0 : ℤ) : ℝ) / 2 ^ 64 : ℝ) + (((((113187093788755730 : ℤ) - 0 : ℤ) : ℝ) / 2 ^ 64 : ℝ)) * I) := by unfold laneC; rw [hd0_eq.1, hd0_eq.2]; norm_num
    rw [h2]; linarith
  have hw_m : ‖((((18445355067807029948 : ℤ) - 0 : ℤ) : ℝ) / 2 ^ 64 + ((((226369926147403917 : ℤ) - 0 : ℤ) : ℝ) / 2 ^ 64) * I) - Complex.exp (2 * π * I / 512)‖ ≤ (32 : ℝ) / 2 ^ 64 := by
    have h1 := norm_sub_cexp_of_cos_sin (P := 64) (cp := 18445355067807029948) (cm := 0) (sp := 226369926147403917) (sm := 0) (by simpa using hw.1) (by simpa using hw.2)
    rw [show ((π * ((2 : ℝ) / 512) : ℝ) : ℂ) * I = 2 * π * I / 512 by push_cast; ring] at h1
    push_cast at h1 ⊢; exact h1.trans (by norm_num)
  have hres := chirp_cert_sound (W := 80) (P := 64) (M := 512) (N := 512) (tol := 36893488147419103232) (e0 := (32 : ℝ) / 2 ^ 64) (ew := (32 : ℝ) / 2 ^ 64) (by positivity) (by positivity) (by omega) hc0_n hd0_m hw_m hdw hcw (by norm_num) (by norm_num)
  intro j hj; exact (hres j hj).trans (by (have hjR : (j : ℝ) ≤ 512 := by exact_mod_cast hj); push_cast; linarith only [hjR])

lemma ch1024_sound : ∀ j ≤ 1024, ‖laneC 80 64 ch1024_crp ch1024_crm ch1024_cip ch1024_cim j - Complex.exp (π * I * ((j : ℂ) ^ 2) / 1024)‖ ≤ ((4834051 : ℝ) / 625000000000000000) := by
  have hd0 := by
    have hc := c_ch1024_d0
    cases hcs : Ival.Ball.cosSinSmall 80 28 (Ival.Ball.divNat 1024 (Ival.Ball.mulInt 1 (Ival.Ball.piB 80))) with
    | none => rw [hcs] at hc; cases hc
    | some p => rcases p with ⟨c, s⟩; rw [hcs] at hc; simp only [Bool.and_eq_true] at hc; exact cs_pi_near' (by omega) hcs hc.1 hc.2
  have hw := by
    have hc := c_ch1024_w
    cases hcs : Ival.Ball.cosSinSmall 80 28 (Ival.Ball.divNat 1024 (Ival.Ball.mulInt 2 (Ival.Ball.piB 80))) with
    | none => rw [hcs] at hc; cases hc
    | some p => rcases p with ⟨c, s⟩; rw [hcs] at hc; simp only [Bool.and_eq_true] at hc; exact cs_pi_near' (by omega) hcs hc.1 hc.2
  have hc0_eq := ch1024_c0; simp only [Bool.and_eq_true, beq_iff_eq] at hc0_eq
  have hd0_eq := ch1024_d0_eq; simp only [Bool.and_eq_true, beq_iff_eq] at hd0_eq
  have hdw := checkCScaleConstW_of_forall 80 80 18446396818965434987 0 113187093788755730 0 64 36893488147419103232 1024 _ _ _ _ _ _ _ _ (fun j hj => by simpa using checkCScaleConstChk_sound 256 80 80 18446396818965434987 0 113187093788755730 0 64 36893488147419103232 4 0 1024 _ _ _ _ _ _ _ _ ch1024_d_rec j (by omega) (by omega))
  have hcw := checkCMulStreamW_of_forall 80 80 80 64 36893488147419103232 1024 _ _ _ _ _ _ _ _ _ _ _ _ (fun j hj => by simpa using checkCMulChk_sound 256 80 80 80 64 36893488147419103232 4 0 1024 _ _ _ _ _ _ _ _ _ _ _ _ ch1024_c_rec j (by omega) (by omega))
  have hc0_n : ‖laneC 80 64 ch1024_crp ch1024_crm ch1024_cip ch1024_cim 0 - 1‖ ≤ (32 : ℝ) / 2 ^ 64 := by
    have : laneC 80 64 ch1024_crp ch1024_crm ch1024_cip ch1024_cim 0 = 1 := by unfold laneC laneInt; rw [hc0_eq.1.1.1, hc0_eq.1.1.2, hc0_eq.1.2, hc0_eq.2]; norm_num
    rw [this, sub_self, norm_zero]; positivity
  have hd0_m : ‖laneC 80 64 ch1024_drp ch1024_drm ch1024_dip ch1024_dim 0 - Complex.exp (π * I / 1024)‖ ≤ (32 : ℝ) / 2 ^ 64 := by
    have h1 := norm_sub_cexp_of_cos_sin (P := 64) (cp := 18446657259819241109) (cm := 0) (sp := 56593813235639762) (sm := 0) (by simpa using hd0.1) (by simpa using hd0.2)
    rw [show ((π * ((1024 : ℝ)⁻¹) : ℝ) : ℂ) * I = π * I / 1024 by push_cast; ring] at h1
    have h2 : laneC 80 64 ch1024_drp ch1024_drm ch1024_dip ch1024_dim 0 = (((((18446657259819241109 : ℤ) - 0 : ℤ) : ℝ) / 2 ^ 64 : ℝ) + (((((56593813235639762 : ℤ) - 0 : ℤ) : ℝ) / 2 ^ 64 : ℝ)) * I) := by unfold laneC; rw [hd0_eq.1, hd0_eq.2]; norm_num
    rw [h2]; linarith
  have hw_m : ‖((((18446396818965434987 : ℤ) - 0 : ℤ) : ℝ) / 2 ^ 64 + ((((113187093788755730 : ℤ) - 0 : ℤ) : ℝ) / 2 ^ 64) * I) - Complex.exp (2 * π * I / 1024)‖ ≤ (32 : ℝ) / 2 ^ 64 := by
    have h1 := norm_sub_cexp_of_cos_sin (P := 64) (cp := 18446396818965434987) (cm := 0) (sp := 113187093788755730) (sm := 0) (by simpa using hw.1) (by simpa using hw.2)
    rw [show ((π * ((2 : ℝ) / 1024) : ℝ) : ℂ) * I = 2 * π * I / 1024 by push_cast; ring] at h1
    push_cast at h1 ⊢; exact h1.trans (by norm_num)
  have hres := chirp_cert_sound (W := 80) (P := 64) (M := 1024) (N := 1024) (tol := 36893488147419103232) (e0 := (32 : ℝ) / 2 ^ 64) (ew := (32 : ℝ) / 2 ^ 64) (by positivity) (by positivity) (by omega) hc0_n hd0_m hw_m hdw hcw (by norm_num) (by norm_num)
  intro j hj; exact (hres j hj).trans (by (have hjR : (j : ℝ) ≤ 1024 := by exact_mod_cast hj); push_cast; linarith only [hjR])

lemma ch2048_sound : ∀ j ≤ 2048, ‖laneC 80 64 ch2048_crp ch2048_crm ch2048_cip ch2048_cim j - Complex.exp (π * I * ((j : ℂ) ^ 2) / 2048)‖ ≤ ((30930373 : ℝ) / 1000000000000000000) := by
  have hd0 := by
    have hc := c_ch2048_d0
    cases hcs : Ival.Ball.cosSinSmall 80 28 (Ival.Ball.divNat 2048 (Ival.Ball.mulInt 1 (Ival.Ball.piB 80))) with
    | none => rw [hcs] at hc; cases hc
    | some p => rcases p with ⟨c, s⟩; rw [hcs] at hc; simp only [Bool.and_eq_true] at hc; exact cs_pi_near' (by omega) hcs hc.1 hc.2
  have hw := by
    have hc := c_ch2048_w
    cases hcs : Ival.Ball.cosSinSmall 80 28 (Ival.Ball.divNat 2048 (Ival.Ball.mulInt 2 (Ival.Ball.piB 80))) with
    | none => rw [hcs] at hc; cases hc
    | some p => rcases p with ⟨c, s⟩; rw [hcs] at hc; simp only [Bool.and_eq_true] at hc; exact cs_pi_near' (by omega) hcs hc.1 hc.2
  have hc0_eq := ch2048_c0; simp only [Bool.and_eq_true, beq_iff_eq] at hc0_eq
  have hd0_eq := ch2048_d0_eq; simp only [Bool.and_eq_true, beq_iff_eq] at hd0_eq
  have hdw := checkCScaleConstW_of_forall 80 80 18446657259819241109 0 56593813235639762 0 64 36893488147419103232 2048 _ _ _ _ _ _ _ _ (fun j hj => by simpa using checkCScaleConstChk_sound 256 80 80 18446657259819241109 0 56593813235639762 0 64 36893488147419103232 8 0 2048 _ _ _ _ _ _ _ _ ch2048_d_rec j (by omega) (by omega))
  have hcw := checkCMulStreamW_of_forall 80 80 80 64 36893488147419103232 2048 _ _ _ _ _ _ _ _ _ _ _ _ (fun j hj => by simpa using checkCMulChk_sound 256 80 80 80 64 36893488147419103232 8 0 2048 _ _ _ _ _ _ _ _ _ _ _ _ ch2048_c_rec j (by omega) (by omega))
  have hc0_n : ‖laneC 80 64 ch2048_crp ch2048_crm ch2048_cip ch2048_cim 0 - 1‖ ≤ (32 : ℝ) / 2 ^ 64 := by
    have : laneC 80 64 ch2048_crp ch2048_crm ch2048_cip ch2048_cim 0 = 1 := by unfold laneC laneInt; rw [hc0_eq.1.1.1, hc0_eq.1.1.2, hc0_eq.1.2, hc0_eq.2]; norm_num
    rw [this, sub_self, norm_zero]; positivity
  have hd0_m : ‖laneC 80 64 ch2048_drp ch2048_drm ch2048_dip ch2048_dim 0 - Complex.exp (π * I / 2048)‖ ≤ (32 : ℝ) / 2 ^ 64 := by
    have h1 := norm_sub_cexp_of_cos_sin (P := 64) (cp := 18446722370224206390) (cm := 0) (sp := 28296939910536374) (sm := 0) (by simpa using hd0.1) (by simpa using hd0.2)
    rw [show ((π * ((2048 : ℝ)⁻¹) : ℝ) : ℂ) * I = π * I / 2048 by push_cast; ring] at h1
    have h2 : laneC 80 64 ch2048_drp ch2048_drm ch2048_dip ch2048_dim 0 = (((((18446722370224206390 : ℤ) - 0 : ℤ) : ℝ) / 2 ^ 64 : ℝ) + (((((28296939910536374 : ℤ) - 0 : ℤ) : ℝ) / 2 ^ 64 : ℝ)) * I) := by unfold laneC; rw [hd0_eq.1, hd0_eq.2]; norm_num
    rw [h2]; linarith
  have hw_m : ‖((((18446657259819241109 : ℤ) - 0 : ℤ) : ℝ) / 2 ^ 64 + ((((56593813235639762 : ℤ) - 0 : ℤ) : ℝ) / 2 ^ 64) * I) - Complex.exp (2 * π * I / 2048)‖ ≤ (32 : ℝ) / 2 ^ 64 := by
    have h1 := norm_sub_cexp_of_cos_sin (P := 64) (cp := 18446657259819241109) (cm := 0) (sp := 56593813235639762) (sm := 0) (by simpa using hw.1) (by simpa using hw.2)
    rw [show ((π * ((2 : ℝ) / 2048) : ℝ) : ℂ) * I = 2 * π * I / 2048 by push_cast; ring] at h1
    push_cast at h1 ⊢; exact h1.trans (by norm_num)
  have hres := chirp_cert_sound (W := 80) (P := 64) (M := 2048) (N := 2048) (tol := 36893488147419103232) (e0 := (32 : ℝ) / 2 ^ 64) (ew := (32 : ℝ) / 2 ^ 64) (by positivity) (by positivity) (by omega) hc0_n hd0_m hw_m hdw hcw (by norm_num) (by norm_num)
  intro j hj; exact (hres j hj).trans (by (have hjR : (j : ℝ) ≤ 2048 := by exact_mod_cast hj); push_cast; linarith only [hjR])

lemma ch4096_sound : ∀ j ≤ 4096, ‖laneC 80 64 ch4096_crp ch4096_crm ch4096_cip ch4096_cim j - Complex.exp (π * I * ((j : ℂ) ^ 2) / 4096)‖ ≤ ((154633 : ℝ) / 1250000000000000) := by
  have hd0 := by
    have hc := c_ch4096_d0
    cases hcs : Ival.Ball.cosSinSmall 80 28 (Ival.Ball.divNat 4096 (Ival.Ball.mulInt 1 (Ival.Ball.piB 80))) with
    | none => rw [hcs] at hc; cases hc
    | some p => rcases p with ⟨c, s⟩; rw [hcs] at hc; simp only [Bool.and_eq_true] at hc; exact cs_pi_near' (by omega) hcs hc.1 hc.2
  have hw := by
    have hc := c_ch4096_w
    cases hcs : Ival.Ball.cosSinSmall 80 28 (Ival.Ball.divNat 4096 (Ival.Ball.mulInt 2 (Ival.Ball.piB 80))) with
    | none => rw [hcs] at hc; cases hc
    | some p => rcases p with ⟨c, s⟩; rw [hcs] at hc; simp only [Bool.and_eq_true] at hc; exact cs_pi_near' (by omega) hcs hc.1 hc.2
  have hc0_eq := ch4096_c0; simp only [Bool.and_eq_true, beq_iff_eq] at hc0_eq
  have hd0_eq := ch4096_d0_eq; simp only [Bool.and_eq_true, beq_iff_eq] at hd0_eq
  have hdw := checkCScaleConstW_of_forall 80 80 18446722370224206390 0 28296939910536374 0 64 36893488147419103232 4096 _ _ _ _ _ _ _ _ (fun j hj => by simpa using checkCScaleConstChk_sound 256 80 80 18446722370224206390 0 28296939910536374 0 64 36893488147419103232 16 0 4096 _ _ _ _ _ _ _ _ ch4096_d_rec j (by omega) (by omega))
  have hcw := checkCMulStreamW_of_forall 80 80 80 64 36893488147419103232 4096 _ _ _ _ _ _ _ _ _ _ _ _ (fun j hj => by simpa using checkCMulChk_sound 256 80 80 80 64 36893488147419103232 16 0 4096 _ _ _ _ _ _ _ _ _ _ _ _ ch4096_c_rec j (by omega) (by omega))
  have hc0_n : ‖laneC 80 64 ch4096_crp ch4096_crm ch4096_cip ch4096_cim 0 - 1‖ ≤ (32 : ℝ) / 2 ^ 64 := by
    have : laneC 80 64 ch4096_crp ch4096_crm ch4096_cip ch4096_cim 0 = 1 := by unfold laneC laneInt; rw [hc0_eq.1.1.1, hc0_eq.1.1.2, hc0_eq.1.2, hc0_eq.2]; norm_num
    rw [this, sub_self, norm_zero]; positivity
  have hd0_m : ‖laneC 80 64 ch4096_drp ch4096_drm ch4096_dip ch4096_dim 0 - Complex.exp (π * I / 4096)‖ ≤ (32 : ℝ) / 2 ^ 64 := by
    have h1 := norm_sub_cexp_of_cos_sin (P := 64) (cp := 18446738647837417334) (cm := 0) (sp := 14148474116859585) (sm := 0) (by simpa using hd0.1) (by simpa using hd0.2)
    rw [show ((π * ((4096 : ℝ)⁻¹) : ℝ) : ℂ) * I = π * I / 4096 by push_cast; ring] at h1
    have h2 : laneC 80 64 ch4096_drp ch4096_drm ch4096_dip ch4096_dim 0 = (((((18446738647837417334 : ℤ) - 0 : ℤ) : ℝ) / 2 ^ 64 : ℝ) + (((((14148474116859585 : ℤ) - 0 : ℤ) : ℝ) / 2 ^ 64 : ℝ)) * I) := by unfold laneC; rw [hd0_eq.1, hd0_eq.2]; norm_num
    rw [h2]; linarith
  have hw_m : ‖((((18446722370224206390 : ℤ) - 0 : ℤ) : ℝ) / 2 ^ 64 + ((((28296939910536374 : ℤ) - 0 : ℤ) : ℝ) / 2 ^ 64) * I) - Complex.exp (2 * π * I / 4096)‖ ≤ (32 : ℝ) / 2 ^ 64 := by
    have h1 := norm_sub_cexp_of_cos_sin (P := 64) (cp := 18446722370224206390) (cm := 0) (sp := 28296939910536374) (sm := 0) (by simpa using hw.1) (by simpa using hw.2)
    rw [show ((π * ((2 : ℝ) / 4096) : ℝ) : ℂ) * I = 2 * π * I / 4096 by push_cast; ring] at h1
    push_cast at h1 ⊢; exact h1.trans (by norm_num)
  have hres := chirp_cert_sound (W := 80) (P := 64) (M := 4096) (N := 4096) (tol := 36893488147419103232) (e0 := (32 : ℝ) / 2 ^ 64) (ew := (32 : ℝ) / 2 ^ 64) (by positivity) (by positivity) (by omega) hc0_n hd0_m hw_m hdw hcw (by norm_num) (by norm_num)
  intro j hj; exact (hres j hj).trans (by (have hjR : (j : ℝ) ≤ 4096 := by exact_mod_cast hj); push_cast; linarith only [hjR])

lemma ch8192_sound : ∀ j ≤ 8192, ‖laneC 80 64 ch8192_crp ch8192_crm ch8192_cip ch8192_cim j - Complex.exp (π * I * ((j : ℂ) ^ 2) / 8192)‖ ≤ ((49479533 : ℝ) / 100000000000000000) := by
  have hd0 := by
    have hc := c_ch8192_d0
    cases hcs : Ival.Ball.cosSinSmall 80 28 (Ival.Ball.divNat 8192 (Ival.Ball.mulInt 1 (Ival.Ball.piB 80))) with
    | none => rw [hcs] at hc; cases hc
    | some p => rcases p with ⟨c, s⟩; rw [hcs] at hc; simp only [Bool.and_eq_true] at hc; exact cs_pi_near' (by omega) hcs hc.1 hc.2
  have hw := by
    have hc := c_ch8192_w
    cases hcs : Ival.Ball.cosSinSmall 80 28 (Ival.Ball.divNat 8192 (Ival.Ball.mulInt 2 (Ival.Ball.piB 80))) with
    | none => rw [hcs] at hc; cases hc
    | some p => rcases p with ⟨c, s⟩; rw [hcs] at hc; simp only [Bool.and_eq_true] at hc; exact cs_pi_near' (by omega) hcs hc.1 hc.2
  have hc0_eq := ch8192_c0; simp only [Bool.and_eq_true, beq_iff_eq] at hc0_eq
  have hd0_eq := ch8192_d0_eq; simp only [Bool.and_eq_true, beq_iff_eq] at hd0_eq
  have hdw := checkCScaleConstW_of_forall 80 80 18446738647837417334 0 14148474116859585 0 64 36893488147419103232 8192 _ _ _ _ _ _ _ _ (fun j hj => by simpa using checkCScaleConstChk_sound 256 80 80 18446738647837417334 0 14148474116859585 0 64 36893488147419103232 32 0 8192 _ _ _ _ _ _ _ _ ch8192_d_rec j (by omega) (by omega))
  have hcw := checkCMulStreamW_of_forall 80 80 80 64 36893488147419103232 8192 _ _ _ _ _ _ _ _ _ _ _ _ (fun j hj => by simpa using checkCMulChk_sound 256 80 80 80 64 36893488147419103232 32 0 8192 _ _ _ _ _ _ _ _ _ _ _ _ ch8192_c_rec j (by omega) (by omega))
  have hc0_n : ‖laneC 80 64 ch8192_crp ch8192_crm ch8192_cip ch8192_cim 0 - 1‖ ≤ (32 : ℝ) / 2 ^ 64 := by
    have : laneC 80 64 ch8192_crp ch8192_crm ch8192_cip ch8192_cim 0 = 1 := by unfold laneC laneInt; rw [hc0_eq.1.1.1, hc0_eq.1.1.2, hc0_eq.1.2, hc0_eq.2]; norm_num
    rw [this, sub_self, norm_zero]; positivity
  have hd0_m : ‖laneC 80 64 ch8192_drp ch8192_drm ch8192_dip ch8192_dim 0 - Complex.exp (π * I / 8192)‖ ≤ (32 : ℝ) / 2 ^ 64 := by
    have h1 := norm_sub_cexp_of_cos_sin (P := 64) (cp := 18446742717241468172) (cm := 0) (sp := 7074237578628774) (sm := 0) (by simpa using hd0.1) (by simpa using hd0.2)
    rw [show ((π * ((8192 : ℝ)⁻¹) : ℝ) : ℂ) * I = π * I / 8192 by push_cast; ring] at h1
    have h2 : laneC 80 64 ch8192_drp ch8192_drm ch8192_dip ch8192_dim 0 = (((((18446742717241468172 : ℤ) - 0 : ℤ) : ℝ) / 2 ^ 64 : ℝ) + (((((7074237578628774 : ℤ) - 0 : ℤ) : ℝ) / 2 ^ 64 : ℝ)) * I) := by unfold laneC; rw [hd0_eq.1, hd0_eq.2]; norm_num
    rw [h2]; linarith
  have hw_m : ‖((((18446738647837417334 : ℤ) - 0 : ℤ) : ℝ) / 2 ^ 64 + ((((14148474116859585 : ℤ) - 0 : ℤ) : ℝ) / 2 ^ 64) * I) - Complex.exp (2 * π * I / 8192)‖ ≤ (32 : ℝ) / 2 ^ 64 := by
    have h1 := norm_sub_cexp_of_cos_sin (P := 64) (cp := 18446738647837417334) (cm := 0) (sp := 14148474116859585) (sm := 0) (by simpa using hw.1) (by simpa using hw.2)
    rw [show ((π * ((2 : ℝ) / 8192) : ℝ) : ℂ) * I = 2 * π * I / 8192 by push_cast; ring] at h1
    push_cast at h1 ⊢; exact h1.trans (by norm_num)
  have hres := chirp_cert_sound (W := 80) (P := 64) (M := 8192) (N := 8192) (tol := 36893488147419103232) (e0 := (32 : ℝ) / 2 ^ 64) (ew := (32 : ℝ) / 2 ^ 64) (by positivity) (by positivity) (by omega) hc0_n hd0_m hw_m hdw hcw (by norm_num) (by norm_num)
  intro j hj; exact (hres j hj).trans (by (have hjR : (j : ℝ) ≤ 8192 := by exact_mod_cast hj); push_cast; linarith only [hjR])

lemma ch16384_sound : ∀ j ≤ 8192, ‖laneC 80 64 ch16384_crp ch16384_crm ch16384_cip ch16384_cim j - Complex.exp (π * I * ((j : ℂ) ^ 2) / 16384)‖ ≤ ((49479533 : ℝ) / 100000000000000000) := by
  have hd0 := by
    have hc := c_ch16384_d0
    cases hcs : Ival.Ball.cosSinSmall 80 28 (Ival.Ball.divNat 16384 (Ival.Ball.mulInt 1 (Ival.Ball.piB 80))) with
    | none => rw [hcs] at hc; cases hc
    | some p => rcases p with ⟨c, s⟩; rw [hcs] at hc; simp only [Bool.and_eq_true] at hc; exact cs_pi_near' (by omega) hcs hc.1 hc.2
  have hw := by
    have hc := c_ch16384_w
    cases hcs : Ival.Ball.cosSinSmall 80 28 (Ival.Ball.divNat 16384 (Ival.Ball.mulInt 2 (Ival.Ball.piB 80))) with
    | none => rw [hcs] at hc; cases hc
    | some p => rcases p with ⟨c, s⟩; rw [hcs] at hc; simp only [Bool.and_eq_true] at hc; exact cs_pi_near' (by omega) hcs hc.1 hc.2
  have hc0_eq := ch16384_c0; simp only [Bool.and_eq_true, beq_iff_eq] at hc0_eq
  have hd0_eq := ch16384_d0_eq; simp only [Bool.and_eq_true, beq_iff_eq] at hd0_eq
  have hdw := checkCScaleConstW_of_forall 80 80 18446742717241468172 0 7074237578628774 0 64 36893488147419103232 8192 _ _ _ _ _ _ _ _ (fun j hj => by simpa using checkCScaleConstChk_sound 256 80 80 18446742717241468172 0 7074237578628774 0 64 36893488147419103232 32 0 8192 _ _ _ _ _ _ _ _ ch16384_d_rec j (by omega) (by omega))
  have hcw := checkCMulStreamW_of_forall 80 80 80 64 36893488147419103232 8192 _ _ _ _ _ _ _ _ _ _ _ _ (fun j hj => by simpa using checkCMulChk_sound 256 80 80 80 64 36893488147419103232 32 0 8192 _ _ _ _ _ _ _ _ _ _ _ _ ch16384_c_rec j (by omega) (by omega))
  have hc0_n : ‖laneC 80 64 ch16384_crp ch16384_crm ch16384_cip ch16384_cim 0 - 1‖ ≤ (32 : ℝ) / 2 ^ 64 := by
    have : laneC 80 64 ch16384_crp ch16384_crm ch16384_cip ch16384_cim 0 = 1 := by unfold laneC laneInt; rw [hc0_eq.1.1.1, hc0_eq.1.1.2, hc0_eq.1.2, hc0_eq.2]; norm_num
    rw [this, sub_self, norm_zero]; positivity
  have hd0_m : ‖laneC 80 64 ch16384_drp ch16384_drm ch16384_dip ch16384_dim 0 - Complex.exp (π * I / 16384)‖ ≤ (32 : ℝ) / 2 ^ 64 := by
    have h1 := norm_sub_cexp_of_cos_sin (P := 64) (cp := 18446743734592527638) (cm := 0) (sp := 3537118854339262) (sm := 0) (by simpa using hd0.1) (by simpa using hd0.2)
    rw [show ((π * ((16384 : ℝ)⁻¹) : ℝ) : ℂ) * I = π * I / 16384 by push_cast; ring] at h1
    have h2 : laneC 80 64 ch16384_drp ch16384_drm ch16384_dip ch16384_dim 0 = (((((18446743734592527638 : ℤ) - 0 : ℤ) : ℝ) / 2 ^ 64 : ℝ) + (((((3537118854339262 : ℤ) - 0 : ℤ) : ℝ) / 2 ^ 64 : ℝ)) * I) := by unfold laneC; rw [hd0_eq.1, hd0_eq.2]; norm_num
    rw [h2]; linarith
  have hw_m : ‖((((18446742717241468172 : ℤ) - 0 : ℤ) : ℝ) / 2 ^ 64 + ((((7074237578628774 : ℤ) - 0 : ℤ) : ℝ) / 2 ^ 64) * I) - Complex.exp (2 * π * I / 16384)‖ ≤ (32 : ℝ) / 2 ^ 64 := by
    have h1 := norm_sub_cexp_of_cos_sin (P := 64) (cp := 18446742717241468172) (cm := 0) (sp := 7074237578628774) (sm := 0) (by simpa using hw.1) (by simpa using hw.2)
    rw [show ((π * ((2 : ℝ) / 16384) : ℝ) : ℂ) * I = 2 * π * I / 16384 by push_cast; ring] at h1
    push_cast at h1 ⊢; exact h1.trans (by norm_num)
  have hres := chirp_cert_sound (W := 80) (P := 64) (M := 16384) (N := 8192) (tol := 36893488147419103232) (e0 := (32 : ℝ) / 2 ^ 64) (ew := (32 : ℝ) / 2 ^ 64) (by positivity) (by positivity) (by omega) hc0_n hd0_m hw_m hdw hcw (by norm_num) (by norm_num)
  intro j hj; exact (hres j hj).trans (by (have hjR : (j : ℝ) ≤ 8192 := by exact_mod_cast hj); push_cast; linarith only [hjR])

lemma ch32768_sound : ∀ j ≤ 8192, ‖laneC 80 64 ch32768_crp ch32768_crm ch32768_cip ch32768_cim j - Complex.exp (π * I * ((j : ℂ) ^ 2) / 32768)‖ ≤ ((49479533 : ℝ) / 100000000000000000) := by
  have hd0 := by
    have hc := c_ch32768_d0
    cases hcs : Ival.Ball.cosSinSmall 80 28 (Ival.Ball.divNat 32768 (Ival.Ball.mulInt 1 (Ival.Ball.piB 80))) with
    | none => rw [hcs] at hc; cases hc
    | some p => rcases p with ⟨c, s⟩; rw [hcs] at hc; simp only [Bool.and_eq_true] at hc; exact cs_pi_near' (by omega) hcs hc.1 hc.2
  have hw := by
    have hc := c_ch32768_w
    cases hcs : Ival.Ball.cosSinSmall 80 28 (Ival.Ball.divNat 32768 (Ival.Ball.mulInt 2 (Ival.Ball.piB 80))) with
    | none => rw [hcs] at hc; cases hc
    | some p => rcases p with ⟨c, s⟩; rw [hcs] at hc; simp only [Bool.and_eq_true] at hc; exact cs_pi_near' (by omega) hcs hc.1 hc.2
  have hc0_eq := ch32768_c0; simp only [Bool.and_eq_true, beq_iff_eq] at hc0_eq
  have hd0_eq := ch32768_d0_eq; simp only [Bool.and_eq_true, beq_iff_eq] at hd0_eq
  have hdw := checkCScaleConstW_of_forall 80 80 18446743734592527638 0 3537118854339262 0 64 36893488147419103232 8192 _ _ _ _ _ _ _ _ (fun j hj => by simpa using checkCScaleConstChk_sound 256 80 80 18446743734592527638 0 3537118854339262 0 64 36893488147419103232 32 0 8192 _ _ _ _ _ _ _ _ ch32768_d_rec j (by omega) (by omega))
  have hcw := checkCMulStreamW_of_forall 80 80 80 64 36893488147419103232 8192 _ _ _ _ _ _ _ _ _ _ _ _ (fun j hj => by simpa using checkCMulChk_sound 256 80 80 80 64 36893488147419103232 32 0 8192 _ _ _ _ _ _ _ _ _ _ _ _ ch32768_c_rec j (by omega) (by omega))
  have hc0_n : ‖laneC 80 64 ch32768_crp ch32768_crm ch32768_cip ch32768_cim 0 - 1‖ ≤ (32 : ℝ) / 2 ^ 64 := by
    have : laneC 80 64 ch32768_crp ch32768_crm ch32768_cip ch32768_cim 0 = 1 := by unfold laneC laneInt; rw [hc0_eq.1.1.1, hc0_eq.1.1.2, hc0_eq.1.2, hc0_eq.2]; norm_num
    rw [this, sub_self, norm_zero]; positivity
  have hd0_m : ‖laneC 80 64 ch32768_drp ch32768_drm ch32768_dip ch32768_dim 0 - Complex.exp (π * I / 32768)‖ ≤ (32 : ℝ) / 2 ^ 64 := by
    have h1 := norm_sub_cexp_of_cos_sin (P := 64) (cp := 18446743988930295427) (cm := 0) (sp := 1768559435297740) (sm := 0) (by simpa using hd0.1) (by simpa using hd0.2)
    rw [show ((π * ((32768 : ℝ)⁻¹) : ℝ) : ℂ) * I = π * I / 32768 by push_cast; ring] at h1
    have h2 : laneC 80 64 ch32768_drp ch32768_drm ch32768_dip ch32768_dim 0 = (((((18446743988930295427 : ℤ) - 0 : ℤ) : ℝ) / 2 ^ 64 : ℝ) + (((((1768559435297740 : ℤ) - 0 : ℤ) : ℝ) / 2 ^ 64 : ℝ)) * I) := by unfold laneC; rw [hd0_eq.1, hd0_eq.2]; norm_num
    rw [h2]; linarith
  have hw_m : ‖((((18446743734592527638 : ℤ) - 0 : ℤ) : ℝ) / 2 ^ 64 + ((((3537118854339262 : ℤ) - 0 : ℤ) : ℝ) / 2 ^ 64) * I) - Complex.exp (2 * π * I / 32768)‖ ≤ (32 : ℝ) / 2 ^ 64 := by
    have h1 := norm_sub_cexp_of_cos_sin (P := 64) (cp := 18446743734592527638) (cm := 0) (sp := 3537118854339262) (sm := 0) (by simpa using hw.1) (by simpa using hw.2)
    rw [show ((π * ((2 : ℝ) / 32768) : ℝ) : ℂ) * I = 2 * π * I / 32768 by push_cast; ring] at h1
    push_cast at h1 ⊢; exact h1.trans (by norm_num)
  have hres := chirp_cert_sound (W := 80) (P := 64) (M := 32768) (N := 8192) (tol := 36893488147419103232) (e0 := (32 : ℝ) / 2 ^ 64) (ew := (32 : ℝ) / 2 ^ 64) (by positivity) (by positivity) (by omega) hc0_n hd0_m hw_m hdw hcw (by norm_num) (by norm_num)
  intro j hj; exact (hres j hj).trans (by (have hjR : (j : ℝ) ≤ 8192 := by exact_mod_cast hj); push_cast; linarith only [hjR])


lemma tf_half_sound : ∀ d ≤ 1921, |(lane 80 tf_half d : ℝ) / 2 ^ 64 - ((1082747501 : ℝ) / 140737488355328) * Real.exp (-π * ((1 : ℝ) / 1024) * ((d : ℝ) / 32) ^ 2)| ≤ ((5327 : ℝ) / 50000000000000000000) := by
  have hrec := tf_rec; simp only [Bool.and_eq_true, beq_iff_eq] at hrec
  have hd0 := exp_pi_near (by omega : 0 < 1048576) c_tf_d0
  have hw := exp_pi_near (by omega : 0 < 524288) c_tf_w
  have hcT : |(141917880451072 : ℝ) / 2 ^ 64 - (1082747501 : ℝ) / 140737488355328| ≤ (16 : ℝ) / 2 ^ 64 := by
    have hb := ballNear64_sound (x := (1082747501 : ℝ) / 140737488355328) (fun _ hv => by cases hv; simpa using mem_ofRat 80 1082747501 140737488355328 (by omega)) c_tf_cT; simpa using hb
  have hdw := checkScaleConstW_of_forall 80 80 18446633539075844480 0 64 36893488147419103232 1921 _ 0 _ 0 (fun j hj => by simpa using checkScaleConstChk_sound 256 80 80 18446633539075844480 0 64 36893488147419103232 8 0 1921 _ 0 _ 0 hrec.1.1.2 j (by omega) (by omega))
  have hew := checkMulStreamW_of_forall 80 80 80 64 36893488147419103232 1921 _ 0 _ 0 _ 0 (fun j hj => by simpa using checkMulChk_sound 256 80 80 80 64 36893488147419103232 8 0 1921 _ 0 _ 0 _ 0 hrec.1.2 j (by omega) (by omega))
  have hsc := checkScaleConstW_of_forall 80 80 141917880451072 0 64 36893488147419103232 1922 _ 0 _ 0 (fun j hj => by simpa using checkScaleConstChk_sound 256 80 80 141917880451072 0 64 36893488147419103232 8 0 1922 _ 0 _ 0 hrec.2 j (by omega) (by omega))
  have her := exp_rec_cert_sound (W := 80) (P := 64) (N := 1921) (tol := 36893488147419103232) (c := 1 / 1024) (y0 := 0) (Δ := 1 / 32) (e0 := 16 / 2 ^ 64) (ew := 16 / 2 ^ 64) (by norm_num) (by norm_num) (by norm_num) (by positivity) (by positivity) (by rw [hrec.1.1.1.1]; norm_num) (by rw [hrec.1.1.1.2]; convert hd0 using 3; push_cast; ring) (by convert hw using 3; push_cast; ring) hdw hew (by norm_num) (by norm_num)
  have hss := scale_const_stream_sound hsc (by simpa using hcT) (Mc := (1082747501 : ℝ) / 140737488355328) (by norm_num) (x := fun d => Real.exp (-π * (1 / 1024) * ((d : ℝ) / 32) ^ 2)) (δx := (13607 : ℝ) / 1000000000000000) (fun j hj => by have := her j (by omega); simp only [laneInt, lane_zero, Nat.cast_zero, sub_zero, zero_add] at this ⊢; rw [show (j : ℝ) * (1 / 32) = (j : ℝ) / 32 by ring] at this; exact this.trans (by (have hjR : (j : ℝ) ≤ 1921 := by exact_mod_cast (by omega : j ≤ 1921)); push_cast; linarith only [hjR])) (by positivity) (by positivity)
  intro d hd; have := hss d (by omega); simp only [laneInt, lane_zero, Nat.cast_zero, sub_zero] at this
  exact this.trans (by (have hex : |Real.exp (-π * (1 / 1024) * ((d : ℝ) / 32) ^ 2)| ≤ 1 := by rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.mpr (by rw [show -π * (1 / 1024) * ((d : ℝ) / 32) ^ 2 = -(π * (1 / 1024) * ((d : ℝ) / 32) ^ 2) by ring]; exact neg_nonpos.mpr (by positivity))); push_cast; linarith only [hex])

lemma tf_zoneC_lane (j : ℕ) (h1 : 5120 ≤ j) (h2 : j < 7169) :
    lane 80 tf_zoneC (j - 5120) = lane 80 tf_half (((j : ℤ) - 7040).natAbs + 1) := by
  unfold tf_zoneC revWidenTree widenTree
  generalize tf_half = x
  obtain ⟨hl_lt, hl⟩ := revWidenTreeAux_spec 80 80 (le_refl 80) 20 1921 (x >>> 80) (by norm_num)
  obtain ⟨_, hr⟩ := widenTreeAux_spec 80 80 (le_refl 80) 20 128 (x >>> 160) (by norm_num)
  rw [lane_add_disjoint hl_lt]; split_ifs with hlt
  · rw [hl _ hlt, lane_shiftRight]; exact congrArg (lane 80 x) (by omega)
  · rw [hr _ (by omega), show (160 : ℕ) = 2 * 80 by rfl, lane_shiftRight_mul]; exact congrArg (lane 80 x) (by omega)


lemma cT_ft_abs_le {y : ℝ} (hy : ((27533 : ℝ) / 50000) ≤ y) :
    |((1082747501 : ℝ) / 140737488355328) * gbh ((1 : ℝ) / 1024) 220 y| ≤ (1 : ℝ) / 10 ^ 20 := by
  unfold gbh; rw [abs_mul, abs_mul, abs_mul]
  have hsq : (2 : ℝ) / Real.sqrt ((1 : ℝ) / 1024) = 64 := by rw [show (1 : ℝ) / 1024 = (1 / 32) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have hex : Real.exp (-π * y ^ 2 / ((1 : ℝ) / 1024)) ≤ (1 : ℝ) / 10 ^ 20 := by
    have he := exp_pi_le (by omega : 0 < 9765625) (by positivity : 0 < 10 ^ 20) c_cT_ft_exp
    have h1 : Real.exp (-π * y ^ 2 / ((1 : ℝ) / 1024)) ≤ Real.exp (π * ((((-3032264356) : ℝ) / 9765625))) := by
      apply Real.exp_le_exp.mpr
      have hysq : ((27533 : ℝ) / 50000) ^ 2 ≤ y ^ 2 := by nlinarith
      have hmul := mul_le_mul_of_nonneg_left hysq pi_pos.le
      linarith
    push_cast at he; exact (h1.trans he).trans_eq (by norm_num)
  rw [hsq, abs_of_pos (by norm_num : (0 : ℝ) < (1082747501 : ℝ) / 140737488355328), abs_of_pos (by norm_num : (0 : ℝ) < 64), abs_of_pos (Real.exp_pos _)]
  have hc := Real.abs_cos_le_one (2 * π * 220 * y)
  have h0 : 0 ≤ Real.exp (-π * y ^ 2 / ((1 : ℝ) / 1024)) := (Real.exp_pos _).le
  nlinarith

lemma allTriples_tail_pos : ∀ y, (224 : ℝ) ≤ y → 0 < gsum allTriples y := by
  apply tail_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · intro p hp; simp only [allGroups, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with ⟨G, hG, hpG⟩; unfold SGroup.toTriples at hpG; rcases List.mem_map.mp hpG with ⟨k, hk, rfl⟩
    have hk' : k < G.len := List.mem_range.mp hk
    rcases hG with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pairCond_of_smax (smax := (96 : ℝ) / 2) (by norm_num [SG0, SGroup.aR]) (by norm_num [SG0, SGroup.aR]) (by norm_num [SG0, SGroup.aR]) (by norm_num) (by unfold SGroup.sR; positivity) (by simp only [SG0, SGroup.sR, Nat.zero_add] at hk' ⊢; exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : k ≤ 96)) (by positivity)) (by norm_num) (by norm_num [SG0, SGroup.aR]) (by norm_num [SG0, SGroup.aR])
    · exact pairCond_of_smax (smax := (160 : ℝ) / 2) (by norm_num [SG1, SGroup.aR]) (by norm_num [SG1, SGroup.aR]) (by norm_num [SG1, SGroup.aR]) (by norm_num) (by unfold SGroup.sR; positivity) (by simp only [SG1, SGroup.sR, Nat.zero_add] at hk' ⊢; exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : k ≤ 160)) (by positivity)) (by norm_num) (by norm_num [SG1, SGroup.aR]) (by norm_num [SG1, SGroup.aR])
    · exact pairCond_of_smax (smax := (880 : ℝ) / 4) (by norm_num [SG2, SGroup.aR]) (by norm_num [SG2, SGroup.aR]) (by norm_num [SG2, SGroup.aR]) (by norm_num) (by unfold SGroup.sR; positivity) (by simp only [SG2, SGroup.sR, Nat.zero_add] at hk' ⊢; exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : k ≤ 880)) (by positivity)) (by norm_num) (by norm_num [SG2, SGroup.aR]) (by norm_num [SG2, SGroup.aR])
    · exact pairCond_of_smax (smax := (880 : ℝ) / 4) (by norm_num [SG3, SGroup.aR]) (by norm_num [SG3, SGroup.aR]) (by norm_num [SG3, SGroup.aR]) (by norm_num) (by unfold SGroup.sR; positivity) (by simp only [SG3, SGroup.sR, Nat.zero_add] at hk' ⊢; exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : k ≤ 880)) (by positivity)) (by norm_num) (by norm_num [SG3, SGroup.aR]) (by norm_num [SG3, SGroup.aR])
    · exact pairCond_of_smax (smax := (880 : ℝ) / 4) (by norm_num [SG4, SGroup.aR]) (by norm_num [SG4, SGroup.aR]) (by norm_num [SG4, SGroup.aR]) (by norm_num) (by unfold SGroup.sR; positivity) (by simp only [SG4, SGroup.sR, Nat.zero_add] at hk' ⊢; exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : k ≤ 880)) (by positivity)) (by norm_num) (by norm_num [SG4, SGroup.aR]) (by norm_num [SG4, SGroup.aR])
    · exact pairCond_of_smax (smax := (880 : ℝ) / 4) (by norm_num [SG5, SGroup.aR]) (by norm_num [SG5, SGroup.aR]) (by norm_num [SG5, SGroup.aR]) (by norm_num) (by unfold SGroup.sR; positivity) (by simp only [SG5, SGroup.sR, Nat.zero_add] at hk' ⊢; exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : k ≤ 880)) (by positivity)) (by norm_num) (by norm_num [SG5, SGroup.aR]) (by norm_num [SG5, SGroup.aR])
    · exact pairCond_of_smax (smax := (880 : ℝ) / 4) (by norm_num [SG6, SGroup.aR]) (by norm_num [SG6, SGroup.aR]) (by norm_num [SG6, SGroup.aR]) (by norm_num) (by unfold SGroup.sR; positivity) (by simp only [SG6, SGroup.sR, Nat.zero_add] at hk' ⊢; exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : k ≤ 880)) (by positivity)) (by norm_num) (by norm_num [SG6, SGroup.aR]) (by norm_num [SG6, SGroup.aR])
    · exact pairCond_of_smax (smax := (240 : ℝ) / 4) (by norm_num [SG7, SGroup.aR]) (by norm_num [SG7, SGroup.aR]) (by norm_num [SG7, SGroup.aR]) (by norm_num) (by unfold SGroup.sR; positivity) (by simp only [SG7, SGroup.sR, Nat.zero_add] at hk' ⊢; exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : k ≤ 240)) (by positivity)) (by norm_num) (by norm_num [SG7, SGroup.aR]) (by norm_num [SG7, SGroup.aR])
    · exact pairCond_of_smax (smax := (192 : ℝ) / 8) (by norm_num [SG8, SGroup.aR]) (by norm_num [SG8, SGroup.aR]) (by norm_num [SG8, SGroup.aR]) (by norm_num) (by unfold SGroup.sR; positivity) (by simp only [SG8, SGroup.sR, Nat.zero_add] at hk' ⊢; exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : k ≤ 192)) (by positivity)) (by norm_num) (by norm_num [SG8, SGroup.aR]) (by norm_num [SG8, SGroup.aR])
    · exact pairCond_of_smax (smax := (160 : ℝ) / 16) (by norm_num [SG9, SGroup.aR]) (by norm_num [SG9, SGroup.aR]) (by norm_num [SG9, SGroup.aR]) (by norm_num) (by unfold SGroup.sR; positivity) (by simp only [SG9, SGroup.sR, Nat.zero_add] at hk' ⊢; exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : k ≤ 160)) (by positivity)) (by norm_num) (by norm_num [SG9, SGroup.aR]) (by norm_num [SG9, SGroup.aR])
    · exact pairCond_of_smax (smax := (96 : ℝ) / 32) (by norm_num [SG10, SGroup.aR]) (by norm_num [SG10, SGroup.aR]) (by norm_num [SG10, SGroup.aR]) (by norm_num) (by unfold SGroup.sR; positivity) (by simp only [SG10, SGroup.sR, Nat.zero_add] at hk' ⊢; exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : k ≤ 96)) (by positivity)) (by norm_num) (by norm_num [SG10, SGroup.aR]) (by norm_num [SG10, SGroup.aR])
    · exact pairCond_of_smax (smax := (96 : ℝ) / 64) (by norm_num [SG11, SGroup.aR]) (by norm_num [SG11, SGroup.aR]) (by norm_num [SG11, SGroup.aR]) (by norm_num) (by unfold SGroup.sR; positivity) (by simp only [SG11, SGroup.sR, Nat.zero_add] at hk' ⊢; exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : k ≤ 96)) (by positivity)) (by norm_num) (by norm_num [SG11, SGroup.aR]) (by norm_num [SG11, SGroup.aR])
  · have hrt : RT (1 / 1024) 220 224 ≤ (64 : ℝ) / 10 ^ 20 := by
      unfold RT; have hsq : (2 : ℝ) / Real.sqrt ((1 : ℝ) / 1024) = 64 := by rw [show (1 : ℝ) / 1024 = (1 / 32) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
      have he := exp_pi_le (by omega : 0 < 64) (by positivity : 0 < 10 ^ 20) c_tail_RT
      rw [hsq, show -π * (1 / (1 / 1024)) * (224 - 0) ^ 2 + π * (1 / 1024) * (224 - 220) ^ 2 = π * (-3288334335 / 64 : ℝ) by ring]; linarith
    have ht0 : tailSum (1 / 1024) 220 224 SG0.toTriples ≤ (1 : ℝ) / 10 ^ 12 := by
      have h1 := exp_pi_le (by omega : 0 < 64) (by positivity : 0 < 100000000000000000000) c_tp_0_1
      have h2 := exp_pi_le (by omega : 0 < 64) (by positivity : 0 < 100000000000000000000) c_tp_0_2
      have h3 := exp_pi_le (by omega : 0 < 64) (by positivity : 0 < 100000000000000000000) c_tp_0_3
      have hsq : 2 / Real.sqrt SG0.aR ≤ 4 := by rw [show SG0.aR = (1 / 2) ^ 2 by norm_num [SG0, SGroup.aR], Real.sqrt_sq (by norm_num)]; norm_num
      refine (tailSum_SGroup_le (smax := (96 : ℝ) / 2) (R := (1 : ℝ) / 100000000000000000000 + (1 : ℝ) / 100000000000000000000 + 4 * ((1 : ℝ) / 100000000000000000000)) SG0 (by norm_num [SG0, SGroup.aR]) (by norm_num) (fun k hk => by simp only [SG0, SGroup.sR, Nat.zero_add] at hk ⊢; exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : k ≤ 96)) (by positivity)) SG0_l1 ?_).trans (by norm_num)
      rw [show -π * SG0.aR * (224 - (96 : ℝ) / 2) ^ 2 + π * (1 / 1024) * (224 - 220) ^ 2 = π * ((-495615 : ℝ) / 64) by simp [SG0, SGroup.aR]; ring,
          show -π * SG0.aR * 224 ^ 2 + π * (1 / 1024) * (224 - 220) ^ 2 = π * ((-802815 : ℝ) / 64) by simp [SG0, SGroup.aR]; ring,
          show -π * (1 / SG0.aR) * 224 ^ 2 + π * (1 / 1024) * (224 - 220) ^ 2 = π * ((-12845055 : ℝ) / 64) by simp [SG0, SGroup.aR]; ring]
      nlinarith [Real.exp_pos (π * ((-12845055 : ℝ) / 64))]
    have ht1 : tailSum (1 / 1024) 220 224 SG1.toTriples ≤ (1 : ℝ) / 10 ^ 12 := by
      have h1 := exp_pi_le (by omega : 0 < 64) (by positivity : 0 < 100000000000000000000) c_tp_1_1
      have h2 := exp_pi_le (by omega : 0 < 64) (by positivity : 0 < 100000000000000000000) c_tp_1_2
      have h3 := exp_pi_le (by omega : 0 < 64) (by positivity : 0 < 100000000000000000000) c_tp_1_3
      have hsq : 2 / Real.sqrt SG1.aR ≤ 4 := by have := isq_1_near; rw [abs_le] at this; linarith
      refine (tailSum_SGroup_le (smax := (160 : ℝ) / 2) (R := (1 : ℝ) / 100000000000000000000 + (1 : ℝ) / 100000000000000000000 + 4 * ((1 : ℝ) / 100000000000000000000)) SG1 (by norm_num [SG1, SGroup.aR]) (by norm_num) (fun k hk => by simp only [SG1, SGroup.sR, Nat.zero_add] at hk ⊢; exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : k ≤ 160)) (by positivity)) SG1_l1 ?_).trans (by norm_num)
      rw [show -π * SG1.aR * (224 - (160 : ℝ) / 2) ^ 2 + π * (1 / 1024) * (224 - 220) ^ 2 = π * ((-663551 : ℝ) / 64) by simp [SG1, SGroup.aR]; ring,
          show -π * SG1.aR * 224 ^ 2 + π * (1 / 1024) * (224 - 220) ^ 2 = π * ((-1605631 : ℝ) / 64) by simp [SG1, SGroup.aR]; ring,
          show -π * (1 / SG1.aR) * 224 ^ 2 + π * (1 / 1024) * (224 - 220) ^ 2 = π * ((-6422527 : ℝ) / 64) by simp [SG1, SGroup.aR]; ring]
      nlinarith [Real.exp_pos (π * ((-6422527 : ℝ) / 64))]
    have ht2 : tailSum (1 / 1024) 220 224 SG2.toTriples ≤ (1 : ℝ) / 10 ^ 12 := by
      have h1 := exp_pi_le (by omega : 0 < 64) (by positivity : 0 < 100000000000000000000) c_tp_2_1
      have h2 := exp_pi_le (by omega : 0 < 64) (by positivity : 0 < 100000000000000000000) c_tp_2_2
      have h3 := exp_pi_le (by omega : 0 < 64) (by positivity : 0 < 100000000000000000000) c_tp_2_3
      have hsq : 2 / Real.sqrt SG2.aR ≤ 4 := by have := isq_2_near; rw [abs_le] at this; linarith
      refine (tailSum_SGroup_le (smax := (880 : ℝ) / 4) (R := (1 : ℝ) / 100000000000000000000 + (1 : ℝ) / 100000000000000000000 + 4 * ((1 : ℝ) / 100000000000000000000)) SG2 (by norm_num [SG2, SGroup.aR]) (by norm_num) (fun k hk => by simp only [SG2, SGroup.sR, Nat.zero_add] at hk ⊢; exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : k ≤ 880)) (by positivity)) SG2_l1 ?_).trans (by norm_num)
      rw [show -π * SG2.aR * (224 - (880 : ℝ) / 4) ^ 2 + π * (1 / 1024) * (224 - 220) ^ 2 = π * ((-1023 : ℝ) / 64) by simp [SG2, SGroup.aR]; ring,
          show -π * SG2.aR * 224 ^ 2 + π * (1 / 1024) * (224 - 220) ^ 2 = π * ((-3211263 : ℝ) / 64) by simp [SG2, SGroup.aR]; ring,
          show -π * (1 / SG2.aR) * 224 ^ 2 + π * (1 / 1024) * (224 - 220) ^ 2 = π * ((-3211263 : ℝ) / 64) by simp [SG2, SGroup.aR]; ring]
      nlinarith [Real.exp_pos (π * ((-3211263 : ℝ) / 64))]
    have ht3 : tailSum (1 / 1024) 220 224 SG3.toTriples ≤ (1 : ℝ) / 10 ^ 12 := by
      have h1 := exp_pi_le (by omega : 0 < 64) (by positivity : 0 < 100000000000000000000) c_tp_3_1
      have h2 := exp_pi_le (by omega : 0 < 64) (by positivity : 0 < 100000000000000000000) c_tp_3_2
      have h3 := exp_pi_le (by omega : 0 < 64) (by positivity : 0 < 100000000000000000000) c_tp_3_3
      have hsq : 2 / Real.sqrt SG3.aR ≤ 4 := by have := isq_3_near; rw [abs_le] at this; linarith
      refine (tailSum_SGroup_le (smax := (880 : ℝ) / 4) (R := (1 : ℝ) / 100000000000000000000 + (1 : ℝ) / 100000000000000000000 + 4 * ((1 : ℝ) / 100000000000000000000)) SG3 (by norm_num [SG3, SGroup.aR]) (by norm_num) (fun k hk => by simp only [SG3, SGroup.sR, Nat.zero_add] at hk ⊢; exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : k ≤ 880)) (by positivity)) SG3_l1 ?_).trans (by norm_num)
      rw [show -π * SG3.aR * (224 - (880 : ℝ) / 4) ^ 2 + π * (1 / 1024) * (224 - 220) ^ 2 = π * ((-2047 : ℝ) / 64) by simp [SG3, SGroup.aR]; ring,
          show -π * SG3.aR * 224 ^ 2 + π * (1 / 1024) * (224 - 220) ^ 2 = π * ((-6422527 : ℝ) / 64) by simp [SG3, SGroup.aR]; ring,
          show -π * (1 / SG3.aR) * 224 ^ 2 + π * (1 / 1024) * (224 - 220) ^ 2 = π * ((-1605631 : ℝ) / 64) by simp [SG3, SGroup.aR]; ring]
      nlinarith [Real.exp_pos (π * ((-1605631 : ℝ) / 64))]
    have ht4 : tailSum (1 / 1024) 220 224 SG4.toTriples ≤ (1 : ℝ) / 10 ^ 12 := by
      have h1 := exp_pi_le (by omega : 0 < 64) (by positivity : 0 < 100000000000000000000) c_tp_4_1
      have h2 := exp_pi_le (by omega : 0 < 64) (by positivity : 0 < 100000000000000000000) c_tp_4_2
      have h3 := exp_pi_le (by omega : 0 < 64) (by positivity : 0 < 100000000000000000000) c_tp_4_3
      have hsq : 2 / Real.sqrt SG4.aR ≤ 4 := by have := isq_4_near; rw [abs_le] at this; linarith
      refine (tailSum_SGroup_le (smax := (880 : ℝ) / 4) (R := (1 : ℝ) / 100000000000000000000 + (1 : ℝ) / 100000000000000000000 + 4 * ((1 : ℝ) / 100000000000000000000)) SG4 (by norm_num [SG4, SGroup.aR]) (by norm_num) (fun k hk => by simp only [SG4, SGroup.sR, Nat.zero_add] at hk ⊢; exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : k ≤ 880)) (by positivity)) SG4_l1 ?_).trans (by norm_num)
      rw [show -π * SG4.aR * (224 - (880 : ℝ) / 4) ^ 2 + π * (1 / 1024) * (224 - 220) ^ 2 = π * ((-4095 : ℝ) / 64) by simp [SG4, SGroup.aR]; ring,
          show -π * SG4.aR * 224 ^ 2 + π * (1 / 1024) * (224 - 220) ^ 2 = π * ((-12845055 : ℝ) / 64) by simp [SG4, SGroup.aR]; ring,
          show -π * (1 / SG4.aR) * 224 ^ 2 + π * (1 / 1024) * (224 - 220) ^ 2 = π * ((-802815 : ℝ) / 64) by simp [SG4, SGroup.aR]; ring]
      nlinarith [Real.exp_pos (π * ((-802815 : ℝ) / 64))]
    have ht5 : tailSum (1 / 1024) 220 224 SG5.toTriples ≤ (1 : ℝ) / 10 ^ 12 := by
      have h1 := exp_pi_le (by omega : 0 < 64) (by positivity : 0 < 100000000000000000000) c_tp_5_1
      have h2 := exp_pi_le (by omega : 0 < 64) (by positivity : 0 < 100000000000000000000) c_tp_5_2
      have h3 := exp_pi_le (by omega : 0 < 64) (by positivity : 0 < 100000000000000000000) c_tp_5_3
      have hsq : 2 / Real.sqrt SG5.aR ≤ 4 := by have := isq_5_near; rw [abs_le] at this; linarith
      refine (tailSum_SGroup_le (smax := (880 : ℝ) / 4) (R := (1 : ℝ) / 100000000000000000000 + (1 : ℝ) / 100000000000000000000 + 4 * ((1 : ℝ) / 100000000000000000000)) SG5 (by norm_num [SG5, SGroup.aR]) (by norm_num) (fun k hk => by simp only [SG5, SGroup.sR, Nat.zero_add] at hk ⊢; exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : k ≤ 880)) (by positivity)) SG5_l1 ?_).trans (by norm_num)
      rw [show -π * SG5.aR * (224 - (880 : ℝ) / 4) ^ 2 + π * (1 / 1024) * (224 - 220) ^ 2 = π * ((-8191 : ℝ) / 64) by simp [SG5, SGroup.aR]; ring,
          show -π * SG5.aR * 224 ^ 2 + π * (1 / 1024) * (224 - 220) ^ 2 = π * ((-25690111 : ℝ) / 64) by simp [SG5, SGroup.aR]; ring,
          show -π * (1 / SG5.aR) * 224 ^ 2 + π * (1 / 1024) * (224 - 220) ^ 2 = π * ((-401407 : ℝ) / 64) by simp [SG5, SGroup.aR]; ring]
      nlinarith [Real.exp_pos (π * ((-401407 : ℝ) / 64))]
    have ht6 : tailSum (1 / 1024) 220 224 SG6.toTriples ≤ (1 : ℝ) / 10 ^ 12 := by
      have h1 := exp_pi_le (by omega : 0 < 64) (by positivity : 0 < 100000000000000000000) c_tp_6_1
      have h2 := exp_pi_le (by omega : 0 < 64) (by positivity : 0 < 100000000000000000000) c_tp_6_2
      have h3 := exp_pi_le (by omega : 0 < 64) (by positivity : 0 < 100000000000000000000) c_tp_6_3
      have hsq : 2 / Real.sqrt SG6.aR ≤ 4 := by have := isq_6_near; rw [abs_le] at this; linarith
      refine (tailSum_SGroup_le (smax := (880 : ℝ) / 4) (R := (1 : ℝ) / 100000000000000000000 + (1 : ℝ) / 100000000000000000000 + 4 * ((1 : ℝ) / 100000000000000000000)) SG6 (by norm_num [SG6, SGroup.aR]) (by norm_num) (fun k hk => by simp only [SG6, SGroup.sR, Nat.zero_add] at hk ⊢; exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : k ≤ 880)) (by positivity)) SG6_l1 ?_).trans (by norm_num)
      rw [show -π * SG6.aR * (224 - (880 : ℝ) / 4) ^ 2 + π * (1 / 1024) * (224 - 220) ^ 2 = π * ((-16383 : ℝ) / 64) by simp [SG6, SGroup.aR]; ring,
          show -π * SG6.aR * 224 ^ 2 + π * (1 / 1024) * (224 - 220) ^ 2 = π * ((-51380223 : ℝ) / 64) by simp [SG6, SGroup.aR]; ring,
          show -π * (1 / SG6.aR) * 224 ^ 2 + π * (1 / 1024) * (224 - 220) ^ 2 = π * ((-200703 : ℝ) / 64) by simp [SG6, SGroup.aR]; ring]
      nlinarith [Real.exp_pos (π * ((-200703 : ℝ) / 64))]
    have ht7 : tailSum (1 / 1024) 220 224 SG7.toTriples ≤ (1 : ℝ) / 10 ^ 12 := by
      have h1 := exp_pi_le (by omega : 0 < 64) (by positivity : 0 < 100000000000000000000) c_tp_7_1
      have h2 := exp_pi_le (by omega : 0 < 64) (by positivity : 0 < 100000000000000000000) c_tp_7_2
      have h3 := exp_pi_le (by omega : 0 < 64) (by positivity : 0 < 100000000000000000000) c_tp_7_3
      have hsq : 2 / Real.sqrt SG7.aR ≤ 4 := by have := isq_7_near; rw [abs_le] at this; linarith
      refine (tailSum_SGroup_le (smax := (240 : ℝ) / 4) (R := (1 : ℝ) / 100000000000000000000 + (1 : ℝ) / 100000000000000000000 + 4 * ((1 : ℝ) / 100000000000000000000)) SG7 (by norm_num [SG7, SGroup.aR]) (by norm_num) (fun k hk => by simp only [SG7, SGroup.sR, Nat.zero_add] at hk ⊢; exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : k ≤ 240)) (by positivity)) SG7_l1 ?_).trans (by norm_num)
      rw [show -π * SG7.aR * (224 - (240 : ℝ) / 4) ^ 2 + π * (1 / 1024) * (224 - 220) ^ 2 = π * ((-55083007 : ℝ) / 64) by simp [SG7, SGroup.aR]; ring,
          show -π * SG7.aR * 224 ^ 2 + π * (1 / 1024) * (224 - 220) ^ 2 = π * ((-102760447 : ℝ) / 64) by simp [SG7, SGroup.aR]; ring,
          show -π * (1 / SG7.aR) * 224 ^ 2 + π * (1 / 1024) * (224 - 220) ^ 2 = π * ((-100351 : ℝ) / 64) by simp [SG7, SGroup.aR]; ring]
      nlinarith [Real.exp_pos (π * ((-100351 : ℝ) / 64))]
    have ht8 : tailSum (1 / 1024) 220 224 SG8.toTriples ≤ (1 : ℝ) / 10 ^ 12 := by
      have h1 := exp_pi_le (by omega : 0 < 64) (by positivity : 0 < 100000000000000000000) c_tp_8_1
      have h2 := exp_pi_le (by omega : 0 < 64) (by positivity : 0 < 100000000000000000000) c_tp_8_2
      have h3 := exp_pi_le (by omega : 0 < 64) (by positivity : 0 < 100000000000000000000) c_tp_8_3
      have hsq : 2 / Real.sqrt SG8.aR ≤ 4 := by have := isq_8_near; rw [abs_le] at this; linarith
      refine (tailSum_SGroup_le (smax := (192 : ℝ) / 8) (R := (1 : ℝ) / 100000000000000000000 + (1 : ℝ) / 100000000000000000000 + 4 * ((1 : ℝ) / 100000000000000000000)) SG8 (by norm_num [SG8, SGroup.aR]) (by norm_num) (fun k hk => by simp only [SG8, SGroup.sR, Nat.zero_add] at hk ⊢; exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : k ≤ 192)) (by positivity)) SG8_l1 ?_).trans (by norm_num)
      rw [show -π * SG8.aR * (224 - (192 : ℝ) / 8) ^ 2 + π * (1 / 1024) * (224 - 220) ^ 2 = π * ((-163839999 : ℝ) / 64) by simp [SG8, SGroup.aR]; ring,
          show -π * SG8.aR * 224 ^ 2 + π * (1 / 1024) * (224 - 220) ^ 2 = π * ((-205520895 : ℝ) / 64) by simp [SG8, SGroup.aR]; ring,
          show -π * (1 / SG8.aR) * 224 ^ 2 + π * (1 / 1024) * (224 - 220) ^ 2 = π * ((-50175 : ℝ) / 64) by simp [SG8, SGroup.aR]; ring]
      nlinarith [Real.exp_pos (π * ((-50175 : ℝ) / 64))]
    have ht9 : tailSum (1 / 1024) 220 224 SG9.toTriples ≤ (1 : ℝ) / 10 ^ 12 := by
      have h1 := exp_pi_le (by omega : 0 < 64) (by positivity : 0 < 100000000000000000000) c_tp_9_1
      have h2 := exp_pi_le (by omega : 0 < 64) (by positivity : 0 < 100000000000000000000) c_tp_9_2
      have h3 := exp_pi_le (by omega : 0 < 64) (by positivity : 0 < 100000000000000000000) c_tp_9_3
      have hsq : 2 / Real.sqrt SG9.aR ≤ 4 := by have := isq_9_near; rw [abs_le] at this; linarith
      refine (tailSum_SGroup_le (smax := (160 : ℝ) / 16) (R := (1 : ℝ) / 100000000000000000000 + (1 : ℝ) / 100000000000000000000 + 4 * ((1 : ℝ) / 100000000000000000000)) SG9 (by norm_num [SG9, SGroup.aR]) (by norm_num) (fun k hk => by simp only [SG9, SGroup.sR, Nat.zero_add] at hk ⊢; exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : k ≤ 160)) (by positivity)) SG9_l1 ?_).trans (by norm_num)
      rw [show -π * SG9.aR * (224 - (160 : ℝ) / 16) ^ 2 + π * (1 / 1024) * (224 - 220) ^ 2 = π * ((-375160831 : ℝ) / 64) by simp [SG9, SGroup.aR]; ring,
          show -π * SG9.aR * 224 ^ 2 + π * (1 / 1024) * (224 - 220) ^ 2 = π * ((-411041791 : ℝ) / 64) by simp [SG9, SGroup.aR]; ring,
          show -π * (1 / SG9.aR) * 224 ^ 2 + π * (1 / 1024) * (224 - 220) ^ 2 = π * ((-25087 : ℝ) / 64) by simp [SG9, SGroup.aR]; ring]
      nlinarith [Real.exp_pos (π * ((-25087 : ℝ) / 64))]
    have ht10 : tailSum (1 / 1024) 220 224 SG10.toTriples ≤ (1 : ℝ) / 10 ^ 12 := by
      have h1 := exp_pi_le (by omega : 0 < 64) (by positivity : 0 < 100000000000000000000) c_tp_10_1
      have h2 := exp_pi_le (by omega : 0 < 64) (by positivity : 0 < 100000000000000000000) c_tp_10_2
      have h3 := exp_pi_le (by omega : 0 < 64) (by positivity : 0 < 100000000000000000000) c_tp_10_3
      have hsq : 2 / Real.sqrt SG10.aR ≤ 4 := by have := isq_10_near; rw [abs_le] at this; linarith
      refine (tailSum_SGroup_le (smax := (96 : ℝ) / 32) (R := (1 : ℝ) / 100000000000000000000 + (1 : ℝ) / 100000000000000000000 + 4 * ((1 : ℝ) / 100000000000000000000)) SG10 (by norm_num [SG10, SGroup.aR]) (by norm_num) (fun k hk => by simp only [SG10, SGroup.sR, Nat.zero_add] at hk ⊢; exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : k ≤ 96)) (by positivity)) SG10_l1 ?_).trans (by norm_num)
      rw [show -π * SG10.aR * (224 - (96 : ℝ) / 32) ^ 2 + π * (1 / 1024) * (224 - 220) ^ 2 = π * ((-800210943 : ℝ) / 64) by simp [SG10, SGroup.aR]; ring,
          show -π * SG10.aR * 224 ^ 2 + π * (1 / 1024) * (224 - 220) ^ 2 = π * ((-822083583 : ℝ) / 64) by simp [SG10, SGroup.aR]; ring,
          show -π * (1 / SG10.aR) * 224 ^ 2 + π * (1 / 1024) * (224 - 220) ^ 2 = π * ((-12543 : ℝ) / 64) by simp [SG10, SGroup.aR]; ring]
      nlinarith [Real.exp_pos (π * ((-12543 : ℝ) / 64))]
    have ht11 : tailSum (1 / 1024) 220 224 SG11.toTriples ≤ (1 : ℝ) / 10 ^ 12 := by
      have h1 := exp_pi_le (by omega : 0 < 64) (by positivity : 0 < 100000000000000000000) c_tp_11_1
      have h2 := exp_pi_le (by omega : 0 < 64) (by positivity : 0 < 100000000000000000000) c_tp_11_2
      have h3 := exp_pi_le (by omega : 0 < 64) (by positivity : 0 < 100000000000000000000) c_tp_11_3
      have hsq : 2 / Real.sqrt SG11.aR ≤ 4 := by have := isq_11_near; rw [abs_le] at this; linarith
      refine (tailSum_SGroup_le (smax := (96 : ℝ) / 64) (R := (1 : ℝ) / 100000000000000000000 + (1 : ℝ) / 100000000000000000000 + 4 * ((1 : ℝ) / 100000000000000000000)) SG11 (by norm_num [SG11, SGroup.aR]) (by norm_num) (fun k hk => by simp only [SG11, SGroup.sR, Nat.zero_add] at hk ⊢; exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : k ≤ 96)) (by positivity)) SG11_l1 ?_).trans (by norm_num)
      rw [show -π * SG11.aR * (224 - (96 : ℝ) / 64) ^ 2 + π * (1 / 1024) * (224 - 220) ^ 2 = π * ((-1622220799 : ℝ) / 64) by simp [SG11, SGroup.aR]; ring,
          show -π * SG11.aR * 224 ^ 2 + π * (1 / 1024) * (224 - 220) ^ 2 = π * ((-1644167167 : ℝ) / 64) by simp [SG11, SGroup.aR]; ring,
          show -π * (1 / SG11.aR) * 224 ^ 2 + π * (1 / 1024) * (224 - 220) ^ 2 = π * ((-6271 : ℝ) / 64) by simp [SG11, SGroup.aR]; ring]
      nlinarith [Real.exp_pos (π * ((-6271 : ℝ) / 64))]
    simp only [allGroups, List.flatMap_cons, List.flatMap_nil, List.append_nil, tailSum_append]; linarith

end SignUnc.Swar
