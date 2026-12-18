module


public import SUCert.SwarCore
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
import SignUnc.Jets

@[expose] public section

namespace SignUnc.Swar

open Finset BigOperators Real Complex


lemma shiftLeft_one_eq (k : Nat) : 1 <<< k = 2 ^ k := by
  simp [Nat.shiftLeft_eq]

lemma lane_eq_div_mod (W X n : Nat) : lane W X n = (X / 2 ^ (n * W)) % 2 ^ W := by
  simp [lane, laneMask, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.and_two_pow_sub_one_eq_mod]

lemma lane_lt (W X n : Nat) : lane W X n < 2 ^ W := by
  rw [lane_eq_div_mod]; exact Nat.mod_lt _ (by positivity)

lemma lane_zero (W n : Nat) : lane W 0 n = 0 := by
  simp [lane_eq_div_mod]

lemma lane_shiftRight (W X n : Nat) : lane W (X >>> W) n = lane W X (n + 1) := by
  simp only [lane_eq_div_mod, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add]
  congr 2; ring

lemma lane_of_lt_pow {W X n L : Nat} (hX : X < 2 ^ (L * W)) (hn : L ≤ n) : lane W X n = 0 := by
  rw [lane_eq_div_mod]
  have h1 : 2 ^ (L * W) ≤ 2 ^ (n * W) := Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right W hn)
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le hX h1)]; simp

lemma eq_sum_lanes (W : Nat) : ∀ (L X : Nat), X < 2 ^ (L * W) →
    X = ∑ k ∈ range L, lane W X k * 2 ^ (k * W)
  | 0, X, hX => by simp at hX; simp [hX]
  | L + 1, X, hX => by
    have hq : X / 2 ^ W < 2 ^ (L * W) := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      calc X < 2 ^ ((L + 1) * W) := hX
        _ = 2 ^ (L * W) * 2 ^ W := by rw [← pow_add]; congr 1; ring
    have ih := eq_sum_lanes W L (X / 2 ^ W) hq
    rw [Finset.sum_range_succ']
    have h0 : lane W X 0 * 2 ^ (0 * W) = X % 2 ^ W := by simp [lane_eq_div_mod]
    have hrest : ∑ k ∈ range L, lane W X (k + 1) * 2 ^ ((k + 1) * W) =
        (∑ k ∈ range L, lane W (X / 2 ^ W) k * 2 ^ (k * W)) * 2 ^ W := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← lane_shiftRight, Nat.shiftRight_eq_div_pow, mul_assoc, ← pow_add]
      congr 2; ring
    rw [h0, hrest, ← ih, mul_comm (X / 2 ^ W), Nat.div_add_mod]

lemma lane_sum_of_lt (W : Nat) (f : Nat → Nat) : ∀ (L n : Nat),
    (∀ k < L, f k < 2 ^ W) →
    lane W (∑ k ∈ range L, f k * 2 ^ (k * W)) n = if n < L then f n else 0
  | 0, n, _ => by simp [lane_zero]
  | L + 1, n, hf => by
    rw [Finset.sum_range_succ']
    have h0 : f 0 < 2 ^ W := hf 0 (by omega)
    have hrest : ∑ k ∈ range L, f (k + 1) * 2 ^ ((k + 1) * W) =
        (∑ k ∈ range L, f (k + 1) * 2 ^ (k * W)) * 2 ^ W := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_assoc, ← pow_add]; congr 2; ring
    rw [hrest, Nat.zero_mul, pow_zero, mul_one]
    cases n with
    | zero =>
      simp only [lane_eq_div_mod, Nat.zero_mul, pow_zero, Nat.div_one, Nat.zero_lt_succ, ↓reduceIte]
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h0]
    | succ m =>
      have hshift : ((∑ k ∈ range L, f (k + 1) * 2 ^ (k * W)) * 2 ^ W + f 0) / 2 ^ W =
          ∑ k ∈ range L, f (k + 1) * 2 ^ (k * W) := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt h0, Nat.zero_add]
      rw [← lane_shiftRight, Nat.shiftRight_eq_div_pow, hshift]
      rw [lane_sum_of_lt W (fun k => f (k + 1)) L m (fun k hk => hf (k + 1) (by omega))]
      by_cases hm : m < L <;> simp [hm]

lemma sum_lanes_lt (W : Nat) (f : Nat → Nat) : ∀ (L : Nat),
    (∀ k < L, f k < 2 ^ W) → ∑ k ∈ range L, f k * 2 ^ (k * W) < 2 ^ (L * W)
  | 0, _ => by simp
  | L + 1, hf => by
    rw [Finset.sum_range_succ]
    have h1 := sum_lanes_lt W f L (fun k hk => hf k (by omega))
    have h2 : f L + 1 ≤ 2 ^ W := hf L (by omega)
    calc ∑ x ∈ range L, f x * 2 ^ (x * W) + f L * 2 ^ (L * W)
        < 2 ^ (L * W) + f L * 2 ^ (L * W) := Nat.add_lt_add_right h1 _
      _ = (f L + 1) * 2 ^ (L * W) := by ring
      _ ≤ 2 ^ W * 2 ^ (L * W) := Nat.mul_le_mul_right _ h2
      _ = 2 ^ ((L + 1) * W) := by rw [← pow_add]; congr 1; ring


lemma testBit_mul_pow2 (a k i : Nat) : (a * 2 ^ k).testBit i = (decide (k ≤ i) && a.testBit (i - k)) := by
  rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]

lemma testBit_two_pow_sub_band {W B b : Nat} (hbW : b < W) (hBb : B ≤ b) :
    (2 ^ W - 2 ^ B).testBit b = true := by
  have h : 2 ^ W - 2 ^ B = (2 ^ (W - B) - 1) * 2 ^ B := by
    rw [Nat.sub_mul, one_mul, ← pow_add, Nat.sub_add_cancel (by omega)]
  rw [h, testBit_mul_pow2, decide_eq_true hBb, Bool.true_and, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true (by omega)

lemma sub_mul_div_eq {t W s : Nat} : (t - W * s) / W = t / W - s :=
  Nat.sub_mul_div t W s

lemma sub_mul_mod_eq {t W s : Nat} (hle : W * s ≤ t) : (t - W * s) % W = t % W := by
  have hd : t = W * s + (t - W * s) := (Nat.add_sub_cancel' hle).symm
  conv_rhs => rw [hd]
  rw [Nat.mul_add_mod]

lemma testBit_repLaneAux (W pat : Nat) (hW : 0 < W) (hpat : pat < 2 ^ W) :
    ∀ (fuel n blk stride i : Nat),
      n < 2 ^ fuel →
      0 < stride →
      (∀ t, blk.testBit t = if t / W < stride then pat.testBit (t % W) else false) →
      (repLaneAux W fuel n blk stride).testBit i =
        if i / W < n * stride then pat.testBit (i % W) else false
  | 0, n, _, _, i, hn, _, _ => by
    have : n = 0 := by omega
    subst this; simp [repLaneAux]
  | fuel + 1, 0, _, _, i, _, _, _ => by simp [repLaneAux]
  | fuel + 1, n + 1, blk, stride, i, hn, hst, hblk => by
    simp only [repLaneAux, Nat.shiftRight_eq_div_pow, pow_one, Nat.shiftLeft_eq]
    have hblk2 : ∀ t, (blk ||| blk * 2 ^ (W * stride)).testBit t =
        if t / W < stride * 2 then pat.testBit (t % W) else false := by
      intro t
      rw [Nat.testBit_lor, testBit_mul_pow2, hblk t]
      by_cases ht : W * stride ≤ t
      · have h1 : ¬ t / W < stride := by
          rw [not_lt]; exact (Nat.le_div_iff_mul_le hW).mpr (by linarith)
        simp only [h1, ↓reduceIte, Bool.false_or, decide_eq_true ht, Bool.true_and,
          hblk (t - W * stride), sub_mul_div_eq, sub_mul_mod_eq ht]
        by_cases hlt : t / W < stride * 2
        · simp only [hlt, show t / W - stride < stride by omega, ↓reduceIte]
        · simp only [hlt, show ¬ t / W - stride < stride by omega, ↓reduceIte]
      · have h1 : t / W < stride := (Nat.div_lt_iff_lt_mul hW).mpr (by linarith)
        simp only [h1, decide_eq_false ht, Bool.false_and, Bool.or_false,
          show t / W < stride * 2 by omega, ↓reduceIte]
    have hn' : (n + 1) / 2 < 2 ^ fuel := by rw [Nat.pow_succ] at hn; omega
    have hodd : (n + 1) &&& 1 = (n + 1) % 2 := by
      simp [Nat.and_two_pow_sub_one_eq_mod (n + 1) 1]
    rw [hodd]
    have ih := testBit_repLaneAux W pat hW hpat fuel ((n + 1) / 2) (blk ||| blk * 2 ^ (W * stride))
      (stride * 2)
    by_cases hp : (n + 1) % 2 = 1
    · simp only [hp, beq_self_eq_true, ↓reduceIte, Nat.testBit_lor, testBit_mul_pow2, hblk i]
      by_cases hi : W * stride ≤ i
      · have h1 : ¬ i / W < stride := by
          rw [not_lt]; exact (Nat.le_div_iff_mul_le hW).mpr (by linarith)
        have ih_i := ih (i - W * stride) hn' (by omega) hblk2
        rw [ih_i, sub_mul_div_eq, sub_mul_mod_eq hi]
        have hlt_ge : stride ≤ i / W := by omega
        have heq : i / W - stride < (n + 1) / 2 * (stride * 2) ↔ i / W < (n + 1) * stride := by
          have hn2 : (n + 1) = 2 * ((n + 1) / 2) + 1 := by omega
          have hsub : i / W - stride + stride = i / W := Nat.sub_add_cancel hlt_ge
          constructor <;> intro h <;> nlinarith
        simp only [h1, ↓reduceIte, Bool.false_or, decide_eq_true hi, Bool.true_and]
        by_cases h : i / W < (n + 1) * stride
        · simp only [h, heq.mpr h, ↓reduceIte]
        · simp only [h, show ¬ i / W - stride < (n + 1) / 2 * (stride * 2) from fun c => h (heq.mp c), ↓reduceIte]
      · have h1 : i / W < stride := (Nat.div_lt_iff_lt_mul hW).mpr (by linarith)
        have h2 : i / W < (n + 1) * stride := by nlinarith
        simp only [h1, decide_eq_false hi, Bool.false_and, Bool.or_false, h2, ↓reduceIte]
    · simp only [hp, beq_iff_eq, ↓reduceIte]
      have ih_i := ih i hn' (by omega) hblk2
      rw [ih_i]
      have heq : (n + 1) / 2 * (stride * 2) = (n + 1) * stride := by
        have hn2 : (n + 1) = 2 * ((n + 1) / 2) := by omega
        nlinarith
      rw [heq]

lemma testBit_repPat {W pat n i : Nat} (hW : 0 < W) (hpat : pat < 2 ^ W) (hn : n < 2 ^ 64) :
    (repPat W pat n).testBit i = if i / W < n then pat.testBit (i % W) else false := by
  unfold repPat
  have h := testBit_repLaneAux W pat hW hpat 64 n pat 1 i hn (by omega) (fun t => by
    by_cases ht : t < W
    · simp only [Nat.div_eq_of_lt ht, Nat.mod_eq_of_lt ht, Nat.zero_lt_one, ↓reduceIte]
    · have : ¬ t / W < 1 := by rw [not_lt]; exact (Nat.le_div_iff_mul_le hW).mpr (by omega)
      simp only [this, ↓reduceIte]
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hpat (Nat.pow_le_pow_right (by omega) (by omega))))
  simpa only [Nat.mul_one] using h

lemma checkBound_sound {W B n X : Nat} (hW : 0 < W) (hn : n < 2 ^ 64)
    (h : checkBound W B n X = true) :
    X < 2 ^ (n * W) ∧ ∀ k < n, lane W X k < 2 ^ B := by
  unfold checkBound at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Nat.shiftRight_eq_div_pow] at h
  obtain ⟨⟨hBW, hdiv⟩, hand⟩ := h
  have hX : X < 2 ^ (n * W) := by
    by_contra hc; push Not at hc
    have := Nat.div_pos hc (by positivity : 0 < 2 ^ (n * W))
    omega
  refine ⟨hX, fun k hk => ?_⟩
  apply Nat.lt_pow_two_of_testBit
  intro b hb
  by_cases hbW : b < W
  · have hbit : (X &&& repPat W ((1 <<< W) - (1 <<< B)) n).testBit (k * W + b) = false := by
      rw [hand]; simp
    rw [Nat.testBit_land] at hbit
    have hpat_lt : (1 <<< W) - (1 <<< B) < 2 ^ W := by
      rw [shiftLeft_one_eq]; exact Nat.sub_lt (by positivity) (by rw [shiftLeft_one_eq]; positivity)
    rw [testBit_repPat hW hpat_lt hn] at hbit
    have hd : (k * W + b) / W = k := by
      rw [mul_comm k W, Nat.mul_add_div hW, Nat.div_eq_of_lt hbW, Nat.add_zero]
    have hm : (k * W + b) % W = b := by
      rw [mul_comm k W, Nat.mul_add_mod, Nat.mod_eq_of_lt hbW]
    rw [hd, hm] at hbit
    simp only [hk, ↓reduceIte] at hbit
    have hpbit : ((1 <<< W) - (1 <<< B)).testBit b = true := by
      rw [shiftLeft_one_eq, shiftLeft_one_eq]; exact testBit_two_pow_sub_band hbW hb
    rw [hpbit, Bool.and_true] at hbit
    rw [lane_eq_div_mod, Nat.testBit_mod_two_pow, decide_eq_true hbW, Bool.true_and,
      Nat.testBit_div_two_pow, Nat.add_comm]
    exact hbit
  · rw [lane_eq_div_mod, Nat.testBit_mod_two_pow, decide_eq_false hbW, Bool.false_and]


lemma lane_mul_conv {W nA nB B X Y : Nat}
    (hX : X < 2 ^ (nA * W)) (hbX : ∀ k < nA, lane W X k < 2 ^ B)
    (hY : Y < 2 ^ (nB * W)) (hbY : ∀ m < nB, lane W Y m < 2 ^ B)
    (hfit : nA * (2 ^ B * 2 ^ B) < 2 ^ W) :
    ∀ n, lane W (X * Y) n =
      ∑ k ∈ range nA, ∑ m ∈ range nB, if k + m = n then lane W X k * lane W Y m else 0 := by
  let L := nA + nB
  let f : Nat → Nat := fun n =>
    ∑ k ∈ range nA, ∑ m ∈ range nB, if k + m = n then lane W X k * lane W Y m else 0
  have hf_lt : ∀ n < L, f n < 2 ^ W := fun n _ => by
    refine lt_of_le_of_lt ?_ hfit
    calc f n ≤ ∑ k ∈ range nA, (2 ^ B * 2 ^ B) := by
          refine Finset.sum_le_sum fun k hk => ?_
          by_cases hm : n - k < nB ∧ k + (n - k) = n
          · rw [Finset.sum_eq_single (n - k)]
            · simp only [hm.2, ↓reduceIte]
              exact Nat.mul_le_mul (hbX k (Finset.mem_range.mp hk)).le (hbY _ hm.1).le
            · intro b _ hbn; simp only [show ¬ k + b = n by omega, ↓reduceIte]
            · intro hc; exact absurd (Finset.mem_range.mpr hm.1) hc
          · rw [Finset.sum_eq_zero]
            · exact Nat.zero_le _
            · intro b hb; simp only [show ¬ k + b = n from fun heq =>
                hm ⟨by have := Finset.mem_range.mp hb; omega, by omega⟩, ↓reduceIte]
      _ = nA * (2 ^ B * 2 ^ B) := by simp
  have hprod : X * Y = ∑ n ∈ range L, f n * 2 ^ (n * W) := by
    conv_lhs => rw [eq_sum_lanes W nA X hX, eq_sum_lanes W nB Y hY]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    calc ∑ k ∈ range nA, ∑ m ∈ range nB, lane W X k * 2 ^ (k * W) * (lane W Y m * 2 ^ (m * W))
        = ∑ k ∈ range nA, ∑ m ∈ range nB,
            ∑ n ∈ range L, (if k + m = n then lane W X k * lane W Y m else 0) * 2 ^ (n * W) := by
          refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun m hm => ?_
          rw [Finset.sum_eq_single (k + m)]
          · simp only [↓reduceIte]; rw [add_mul, pow_add]; ring
          · intro b _ hne; simp [Ne.symm hne]
          · intro hc; exfalso; apply hc; rw [Finset.mem_range]
            have := Finset.mem_range.mp hk; have := Finset.mem_range.mp hm; omega
      _ = ∑ n ∈ range L, f n * 2 ^ (n * W) := by
          simp_rw [Finset.sum_comm (s := range nB) (t := range L)]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun n _ => ?_
          simp only [f, Finset.sum_mul]
  intro n
  rw [hprod, lane_sum_of_lt W f L n hf_lt]
  by_cases hn : n < L
  · simp only [hn, ↓reduceIte, f]
  · simp only [hn, ↓reduceIte]
    symm; refine Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun m hm => ?_
    have := Finset.mem_range.mp hk; have := Finset.mem_range.mp hm
    simp only [show ¬ k + m = n by omega, ↓reduceIte]

theorem convEqCheck_sound {W B nA nB shift lenOut ap am bp bm zp zm : Nat}
    (hW : 2 ≤ W) (hnA : nA < 2 ^ 64) (hnB : nB < 2 ^ 64) (hlo : lenOut < 2 ^ 64)
    (hap : checkBound W B nA ap = true) (ham : checkBound W B nA am = true)
    (hbp : checkBound W B nB bp = true) (hbm : checkBound W B nB bm = true)
    (hzp : checkBound W (W - 2) lenOut zp = true) (hzm : checkBound W (W - 2) lenOut zm = true)
    (hfit : 2 * (nA * (2 ^ B * 2 ^ B)) + 2 ^ (W - 2) < 2 ^ W)
    (hchk : convEqCheck W shift lenOut ap am bp bm zp zm = true) :
    ∀ j < lenOut,
      laneInt W zp zm j =
        ∑ k ∈ range nA, ∑ m ∈ range nB,
          if k + m = shift + j then laneInt W ap am k * laneInt W bp bm m else 0 := by
  have hW0 : 0 < W := by omega
  obtain ⟨hap_lt, hap_b⟩ := checkBound_sound hW0 hnA hap
  obtain ⟨ham_lt, ham_b⟩ := checkBound_sound hW0 hnA ham
  obtain ⟨hbp_lt, hbp_b⟩ := checkBound_sound hW0 hnB hbp
  obtain ⟨hbm_lt, hbm_b⟩ := checkBound_sound hW0 hnB hbm
  obtain ⟨hzp_lt, hzp_b⟩ := checkBound_sound hW0 hlo hzp
  obtain ⟨hzm_lt, hzm_b⟩ := checkBound_sound hW0 hlo hzm
  have hfit1 : nA * (2 ^ B * 2 ^ B) < 2 ^ W := by
    have h0 : 0 ≤ nA * (2 ^ B * 2 ^ B) := Nat.zero_le _
    have h1 : 0 ≤ 2 ^ (W - 2) := Nat.zero_le _
    linarith
  have c_pp := lane_mul_conv hap_lt hap_b hbp_lt hbp_b hfit1
  have c_mm := lane_mul_conv ham_lt ham_b hbm_lt hbm_b hfit1
  have c_pm := lane_mul_conv hap_lt hap_b hbm_lt hbm_b hfit1
  have c_mp := lane_mul_conv ham_lt ham_b hbp_lt hbp_b hfit1
  have bound_c : ∀ u v, (∀ k < nA, lane W u k < 2 ^ B) → (∀ m < nB, lane W v m < 2 ^ B) →
      u < 2 ^ (nA * W) → v < 2 ^ (nB * W) → ∀ n, lane W (u * v) n ≤ nA * (2 ^ B * 2 ^ B) := by
    intro u v hu hv hul hvl n
    rw [lane_mul_conv hul hu hvl hv hfit1]
    calc _ ≤ ∑ k ∈ range nA, (2 ^ B * 2 ^ B) := by
          refine Finset.sum_le_sum fun k hk => ?_
          by_cases hm : n - k < nB ∧ k + (n - k) = n
          · rw [Finset.sum_eq_single (n - k)]
            · simp only [hm.2, ↓reduceIte]; exact Nat.mul_le_mul (hu k (Finset.mem_range.mp hk)).le (hv _ hm.1).le
            · intro b _ hne; simp only [show ¬ k + b = n by omega, ↓reduceIte]
            · intro hc; exact absurd (Finset.mem_range.mpr hm.1) hc
          · rw [Finset.sum_eq_zero]; · exact Nat.zero_le _
            · intro b hb; simp only [show ¬ k + b = n from fun heq =>
                hm ⟨by have := Finset.mem_range.mp hb; omega, by omega⟩, ↓reduceIte]
      _ = _ := by simp
  have lane_add_of_lt : ∀ (U V : Nat), (∀ n, lane W U n + lane W V n < 2 ^ W) →
      ∀ n, lane W (U + V) n = lane W U n + lane W V n := by
    intro U V huv n
    let L := max U V + n + 1
    have hLW : L ≤ L * W := Nat.le_mul_of_pos_right L hW0
    have hUL : U < 2 ^ (L * W) :=
      lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by omega) (by omega))
    have hVL : V < 2 ^ (L * W) :=
      lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by omega) (by omega))
    conv_lhs => rw [eq_sum_lanes W L U hUL, eq_sum_lanes W L V hVL, ← Finset.sum_add_distrib]
    simp_rw [← add_mul]
    rw [lane_sum_of_lt W (fun k => lane W U k + lane W V k) L n (fun k _ => huv k)]
    simp only [show n < L by omega, ↓reduceIte]
  have lane_win : ∀ (U j : Nat), j < lenOut →
      lane W ((U >>> (shift * W)) &&& ((1 <<< (lenOut * W)) - 1)) j = lane W U (shift + j) := by
    intro U j hj
    simp only [lane_eq_div_mod, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, one_mul,
      Nat.and_two_pow_sub_one_eq_mod]
    have hsplit : 2 ^ (lenOut * W) = 2 ^ (j * W) * 2 ^ ((lenOut - j) * W) := by
      rw [← pow_add, ← add_mul]; congr 2; omega
    have hq : U / 2 ^ (shift * W) % 2 ^ (lenOut * W) / 2 ^ (j * W) =
        U / 2 ^ (shift * W) / 2 ^ (j * W) % 2 ^ ((lenOut - j) * W) := by
      rw [hsplit, Nat.mod_mul_right_div_self]
    rw [hq, Nat.div_div_eq_div_mul, ← pow_add]
    have hdvd : 2 ^ W ∣ 2 ^ ((lenOut - j) * W) :=
      Nat.pow_dvd_pow 2 (Nat.le_mul_of_pos_left W (by omega))
    rw [Nat.mod_mod_of_dvd _ hdvd]
    congr 2; ring
  have lane_win_lt : ∀ (U j : Nat),
      lane W ((U >>> (shift * W)) &&& ((1 <<< (lenOut * W)) - 1)) j =
        if j < lenOut then lane W U (shift + j) else 0 := by
    intro U j
    by_cases hj : j < lenOut
    · simp only [hj, ↓reduceIte, lane_win U j hj]
    · simp only [hj, ↓reduceIte]
      refine lane_of_lt_pow (L := lenOut) ?_ (by omega)
      rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_lt _ (by positivity)
  have h1 : ∀ n, lane W (ap * bp + am * bm) n = lane W (ap * bp) n + lane W (am * bm) n :=
    lane_add_of_lt _ _ fun n => by
      have ha := bound_c ap bp hap_b hbp_b hap_lt hbp_lt n
      have hb := bound_c am bm ham_b hbm_b ham_lt hbm_lt n
      have hc : 0 ≤ 2 ^ (W - 2) := Nat.zero_le _
      linarith
  have h2 : ∀ n, lane W (ap * bm + am * bp) n = lane W (ap * bm) n + lane W (am * bp) n :=
    lane_add_of_lt _ _ fun n => by
      have ha := bound_c ap bm hap_b hbm_b hap_lt hbm_lt n
      have hb := bound_c am bp ham_b hbp_b ham_lt hbp_lt n
      have hc : 0 ≤ 2 ^ (W - 2) := Nat.zero_le _
      linarith
  unfold convEqCheck at hchk
  simp only [beq_iff_eq] at hchk
  intro j hj
  have hl := congrArg (fun t => lane W t j) hchk
  rw [lane_add_of_lt, lane_add_of_lt] at hl
  · rw [lane_win _ j hj, lane_win _ j hj, h1, h2, c_pp, c_mm, c_pm, c_mp] at hl
    unfold laneInt
    have hz : ((∑ k ∈ range nA, ∑ m ∈ range nB, if k + m = shift + j then lane W ap k * lane W bp m else 0 : Nat) : Int)
        + ((∑ k ∈ range nA, ∑ m ∈ range nB, if k + m = shift + j then lane W am k * lane W bm m else 0 : Nat) : Int)
        + (lane W zm j : Int)
        = ((∑ k ∈ range nA, ∑ m ∈ range nB, if k + m = shift + j then lane W ap k * lane W bm m else 0 : Nat) : Int)
        + ((∑ k ∈ range nA, ∑ m ∈ range nB, if k + m = shift + j then lane W am k * lane W bp m else 0 : Nat) : Int)
        + (lane W zp j : Int) := by exact_mod_cast hl
    have hexp : ∑ k ∈ range nA, ∑ m ∈ range nB,
          (if k + m = shift + j then ((lane W ap k : Int) - lane W am k) * ((lane W bp m : Int) - lane W bm m) else 0)
        = (((∑ k ∈ range nA, ∑ m ∈ range nB, if k + m = shift + j then lane W ap k * lane W bp m else 0 : Nat) : Int)
          + ((∑ k ∈ range nA, ∑ m ∈ range nB, if k + m = shift + j then lane W am k * lane W bm m else 0 : Nat) : Int))
        - (((∑ k ∈ range nA, ∑ m ∈ range nB, if k + m = shift + j then lane W ap k * lane W bm m else 0 : Nat) : Int)
          + ((∑ k ∈ range nA, ∑ m ∈ range nB, if k + m = shift + j then lane W am k * lane W bp m else 0 : Nat) : Int)) := by
      push_cast; simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_
      split_ifs <;> ring
    linarith
  · intro n; rw [lane_win_lt]; split_ifs with hn
    · rw [h2]; have := bound_c ap bm hap_b hbm_b hap_lt hbm_lt (shift + n)
      have := bound_c am bp ham_b hbp_b ham_lt hbp_lt (shift + n)
      have := hzp_b n hn; linarith
    · rw [Nat.zero_add]; exact lane_lt W zp n
  · intro n; rw [lane_win_lt]; split_ifs with hn
    · rw [h1]; have := bound_c ap bp hap_b hbp_b hap_lt hbp_lt (shift + n)
      have := bound_c am bm ham_b hbm_b ham_lt hbm_lt (shift + n)
      have := hzm_b n hn; linarith
    · rw [Nat.zero_add]; exact lane_lt W zm n


lemma abs_nat_sub_le {u v tol : Nat}
    (h : (if u ≤ v then decide (v - u ≤ tol) else decide (u - v ≤ tol)) = true) :
    |(u : Int) - (v : Int)| ≤ (tol : Int) := by
  split_ifs at h with huv
  · rw [decide_eq_true_eq] at h; rw [abs_le]; omega
  · rw [decide_eq_true_eq] at h; rw [abs_le]; omega

theorem checkMulStream_sound (W P tol : Nat) :
    ∀ (n ap am bp bm zp zm : Nat),
      checkMulStream W P tol n ap am bp bm zp zm = true →
      ∀ j < n, |laneInt W ap am j * laneInt W bp bm j - laneInt W zp zm j * (2 ^ P : Int)| ≤ tol
  | 0, _, _, _, _, _, _, _, j, hj => by omega
  | n + 1, ap, am, bp, bm, zp, zm, h, j, hj => by
    simp only [checkMulStream, Bool.and_eq_true] at h
    cases j with
    | zero =>
      unfold laneMulNear at h
      have habs := abs_nat_sub_le h.1
      simp only [Nat.shiftLeft_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at habs
      unfold laneInt lane
      simp only [Nat.zero_mul, Nat.shiftRight_zero]
      convert habs using 2; ring
    | succ m =>
      have ih := checkMulStream_sound W P tol n _ _ _ _ _ _ h.2 m (by omega)
      simpa only [laneInt, lane_shiftRight] using ih

theorem checkCMulStream_sound (W P tol : Nat) :
    ∀ (n arp arm aip aim brp brm bip bim zrp zrm zip_ zim : Nat),
      checkCMulStream W P tol n arp arm aip aim brp brm bip bim zrp zrm zip_ zim = true →
      ∀ j < n,
        |(laneInt W arp arm j * laneInt W brp brm j - laneInt W aip aim j * laneInt W bip bim j) -
            laneInt W zrp zrm j * (2 ^ P : Int)| ≤ tol ∧
        |(laneInt W arp arm j * laneInt W bip bim j + laneInt W aip aim j * laneInt W brp brm j) -
            laneInt W zip_ zim j * (2 ^ P : Int)| ≤ tol
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, j, hj => by omega
  | n + 1, arp, arm, aip, aim, brp, brm, bip, bim, zrp, zrm, zip_, zim, h, j, hj => by
    simp only [checkCMulStream, Bool.and_eq_true] at h
    cases j with
    | zero =>
      have hR := abs_nat_sub_le h.1.1
      have hI := abs_nat_sub_le h.1.2
      simp only [Nat.shiftLeft_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hR hI
      unfold laneInt lane
      simp only [Nat.zero_mul, Nat.shiftRight_zero]
      constructor
      · convert hR using 2; ring
      · convert hI using 2; ring
    | succ m =>
      have ih := checkCMulStream_sound W P tol n _ _ _ _ _ _ _ _ _ _ _ _ h.2 m (by omega)
      simpa only [laneInt, lane_shiftRight] using ih


theorem bluestein_exp (M k j : ℕ) (hM : (M : ℂ) ≠ 0) :
    Complex.exp (2 * π * I * (k : ℂ) * (j : ℂ) / M) =
      Complex.exp (π * I * ((j : ℂ) ^ 2) / M) *
      Complex.exp (π * I * ((k : ℂ) ^ 2) / M) *
      Complex.exp (-(π * I * (((j : ℂ) - (k : ℂ)) ^ 2) / M)) := by
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1; field_simp; ring

theorem bluestein_sum {M K : ℕ} (hM : (M : ℂ) ≠ 0) (c : ℕ → ℂ) (j : ℕ) :
    ∑ k ∈ range K, c k * Complex.exp (2 * π * I * (k : ℂ) * (j : ℂ) / M) =
      Complex.exp (π * I * ((j : ℂ) ^ 2) / M) *
        ∑ k ∈ range K, (c k * Complex.exp (π * I * ((k : ℂ) ^ 2) / M)) *
          Complex.exp (-(π * I * (((j : ℂ) - (k : ℂ)) ^ 2) / M)) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [bluestein_exp M k j hM]; ring


theorem quadNodeOK_sound {b0 b1 b2 : Int} {r3 K : Nat}
    (h : quadNodeOK b0 b1 b2 r3 K = true)
    {u rem : ℝ} (hu : |u| ≤ 1) (hrem : |rem| ≤ (r3 : ℝ)) :
    (K : ℝ) < (b0 : ℝ) + (b1 : ℝ) * u + (b2 : ℝ) * u ^ 2 + rem := by
  unfold quadNodeOK at h; dsimp only at h
  have hr_lo : -(r3 : ℝ) ≤ rem := (abs_le.mp hrem).1
  have hu2 : u ^ 2 ≤ 1 := sq_le_one_iff_abs_le_one u |>.mpr hu
  split_ifs at h with hlin
  · have hlinI : (((b1.natAbs + b2.natAbs + r3 + K : Nat) : Int) : ℝ) < (b0 : ℝ) := Int.cast_lt.mpr hlin
    push_cast at hlinI
    have hb1 : |(b1 : ℝ) * u| ≤ |(b1 : ℝ)| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hu
    have hb2 : |(b2 : ℝ) * u ^ 2| ≤ |(b2 : ℝ)| := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg u)]
      exact mul_le_of_le_one_right (abs_nonneg _) hu2
    linarith [(abs_le.mp hb1).1, (abs_le.mp hb2).1]
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨ha2, ha0⟩, hdisc⟩ := h
    have ha2R : (0 : ℝ) < (b2 : ℝ) - (r3 : ℝ) := by exact_mod_cast ha2
    have hdiscR : (b1 : ℝ) ^ 2 < 4 * ((b2 : ℝ) - (r3 : ℝ)) * ((b0 : ℝ) - ((r3 : ℝ) + (K : ℝ))) := by
      have : ((b1 * b1 : Int) : ℝ) < ((4 * (b2 - (r3 : Int)) * (b0 - ((r3 + K : Nat) : Int)) : Int) : ℝ) := by
        exact_mod_cast hdisc
      push_cast at this; linarith
    have hsq : 0 ≤ (2 * ((b2 : ℝ) - (r3 : ℝ)) * u + (b1 : ℝ)) ^ 2 := sq_nonneg _
    have hval : 0 < 4 * ((b2 : ℝ) - (r3 : ℝ)) *
        ((b0 : ℝ) - ((r3 : ℝ) + (K : ℝ)) + (b1 : ℝ) * u + ((b2 : ℝ) - (r3 : ℝ)) * u ^ 2) := by
      nlinarith
    have hpos : 0 < (b0 : ℝ) - ((r3 : ℝ) + (K : ℝ)) + (b1 : ℝ) * u + ((b2 : ℝ) - (r3 : ℝ)) * u ^ 2 := by
      nlinarith
    have hr3u : (r3 : ℝ) * u ^ 2 ≥ 0 := by positivity
    nlinarith


theorem checkMulStreamW_sound (Wa Wb Wz P tol : Nat) :
    ∀ (n ap am bp bm zp zm : Nat),
      checkMulStreamW Wa Wb Wz (laneMask Wa) (laneMask Wb) (laneMask Wz) P tol n ap am bp bm zp zm = true →
      ∀ j < n, |laneInt Wa ap am j * laneInt Wb bp bm j - laneInt Wz zp zm j * (2 ^ P : Int)| ≤ tol
  | 0, _, _, _, _, _, _, _, j, hj => by omega
  | n + 1, ap, am, bp, bm, zp, zm, h, j, hj => by
    simp only [checkMulStreamW, Bool.and_eq_true] at h
    cases j with
    | zero =>
      unfold laneMulNear at h
      have habs := abs_nat_sub_le h.1
      simp only [Nat.shiftLeft_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at habs
      unfold laneInt lane; simp only [Nat.zero_mul, Nat.shiftRight_zero]
      convert habs using 2; ring
    | succ m =>
      have ih := checkMulStreamW_sound Wa Wb Wz P tol n _ _ _ _ _ _ h.2 m (by omega)
      simpa only [laneInt, lane_shiftRight] using ih

theorem checkCMulStreamW_sound (Wa Wb Wz P tol : Nat) :
    ∀ (n arp arm aip aim brp brm bip bim zrp zrm zip_ zim : Nat),
      checkCMulStreamW Wa Wb Wz (laneMask Wa) (laneMask Wb) (laneMask Wz) P tol n
        arp arm aip aim brp brm bip bim zrp zrm zip_ zim = true →
      ∀ j < n,
        |(laneInt Wa arp arm j * laneInt Wb brp brm j - laneInt Wa aip aim j * laneInt Wb bip bim j) -
            laneInt Wz zrp zrm j * (2 ^ P : Int)| ≤ tol ∧
        |(laneInt Wa arp arm j * laneInt Wb bip bim j + laneInt Wa aip aim j * laneInt Wb brp brm j) -
            laneInt Wz zip_ zim j * (2 ^ P : Int)| ≤ tol
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, j, hj => by omega
  | n + 1, arp, arm, aip, aim, brp, brm, bip, bim, zrp, zrm, zip_, zim, h, j, hj => by
    simp only [checkCMulStreamW, Bool.and_eq_true] at h
    cases j with
    | zero =>
      have hR := abs_nat_sub_le h.1.1; have hI := abs_nat_sub_le h.1.2
      simp only [Nat.shiftLeft_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hR hI
      unfold laneInt lane; simp only [Nat.zero_mul, Nat.shiftRight_zero]
      exact ⟨by convert hR using 2; ring, by convert hI using 2; ring⟩
    | succ m =>
      have ih := checkCMulStreamW_sound Wa Wb Wz P tol n _ _ _ _ _ _ _ _ _ _ _ _ h.2 m (by omega)
      simpa only [laneInt, lane_shiftRight] using ih

theorem checkReCMulStreamW_sound (Wa Wb Wz P tol : Nat) :
    ∀ (n arp arm aip aim brp brm bip bim zrp zrm : Nat),
      checkReCMulStreamW Wa Wb Wz (laneMask Wa) (laneMask Wb) (laneMask Wz) P tol n
        arp arm aip aim brp brm bip bim zrp zrm = true →
      ∀ j < n,
        |(laneInt Wa arp arm j * laneInt Wb brp brm j - laneInt Wa aip aim j * laneInt Wb bip bim j) -
            laneInt Wz zrp zrm j * (2 ^ P : Int)| ≤ tol
  | 0, _, _, _, _, _, _, _, _, _, _, _, j, hj => by omega
  | n + 1, arp, arm, aip, aim, brp, brm, bip, bim, zrp, zrm, h, j, hj => by
    simp only [checkReCMulStreamW, Bool.and_eq_true] at h
    cases j with
    | zero =>
      have hR := abs_nat_sub_le h.1
      simp only [Nat.shiftLeft_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hR
      unfold laneInt lane; simp only [Nat.zero_mul, Nat.shiftRight_zero]
      convert hR using 2; ring
    | succ m =>
      have ih := checkReCMulStreamW_sound Wa Wb Wz P tol n _ _ _ _ _ _ _ _ _ _ h.2 m (by omega)
      simpa only [laneInt, lane_shiftRight] using ih

theorem checkScaleConstW_sound (Wa Wz cp cm P tol : Nat) :
    ∀ (n ap am zp zm : Nat),
      checkScaleConstW Wa Wz (laneMask Wa) (laneMask Wz) cp cm P tol n ap am zp zm = true →
      ∀ j < n, |laneInt Wa ap am j * ((cp : Int) - cm) - laneInt Wz zp zm j * (2 ^ P : Int)| ≤ tol
  | 0, _, _, _, _, _, j, hj => by omega
  | n + 1, ap, am, zp, zm, h, j, hj => by
    simp only [checkScaleConstW, Bool.and_eq_true] at h
    cases j with
    | zero =>
      unfold laneMulNear at h
      have habs := abs_nat_sub_le h.1
      simp only [Nat.shiftLeft_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at habs
      unfold laneInt lane; simp only [Nat.zero_mul, Nat.shiftRight_zero]
      convert habs using 2; ring
    | succ m =>
      have ih := checkScaleConstW_sound Wa Wz cp cm P tol n _ _ _ _ h.2 m (by omega)
      simpa only [laneInt, lane_shiftRight] using ih

theorem checkCScaleConstW_sound (Wa Wz crp crm cip cim P tol : Nat) :
    ∀ (n arp arm aip aim zrp zrm zip_ zim : Nat),
      checkCScaleConstW Wa Wz (laneMask Wa) (laneMask Wz) crp crm cip cim P tol n
        arp arm aip aim zrp zrm zip_ zim = true →
      ∀ j < n,
        |(laneInt Wa arp arm j * ((crp : Int) - crm) - laneInt Wa aip aim j * ((cip : Int) - cim)) -
            laneInt Wz zrp zrm j * (2 ^ P : Int)| ≤ tol ∧
        |(laneInt Wa arp arm j * ((cip : Int) - cim) + laneInt Wa aip aim j * ((crp : Int) - crm)) -
            laneInt Wz zip_ zim j * (2 ^ P : Int)| ≤ tol
  | 0, _, _, _, _, _, _, _, _, _, j, hj => by omega
  | n + 1, arp, arm, aip, aim, zrp, zrm, zip_, zim, h, j, hj => by
    simp only [checkCScaleConstW, Bool.and_eq_true] at h
    cases j with
    | zero =>
      have hR := abs_nat_sub_le h.1.1; have hI := abs_nat_sub_le h.1.2
      simp only [Nat.shiftLeft_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hR hI
      unfold laneInt lane; simp only [Nat.zero_mul, Nat.shiftRight_zero]
      exact ⟨by convert hR using 2; ring, by convert hI using 2; ring⟩
    | succ m =>
      have ih := checkCScaleConstW_sound Wa Wz crp crm cip cim P tol n _ _ _ _ _ _ _ _ h.2 m (by omega)
      simpa only [laneInt, lane_shiftRight] using ih

theorem checkMulIdxW_sound (Wa Wz : Nat) :
    ∀ (n k ap am zp zm : Nat),
      checkMulIdxW Wa Wz (laneMask Wa) (laneMask Wz) n k ap am zp zm = true →
      ∀ j < n, laneInt Wz zp zm j = laneInt Wa ap am j * ((k + j : Nat) : Int)
  | 0, _, _, _, _, _, _, j, hj => by omega
  | n + 1, k, ap, am, zp, zm, h, j, hj => by
    simp only [checkMulIdxW, Bool.and_eq_true, beq_iff_eq] at h
    cases j with
    | zero =>
      unfold laneInt lane; simp only [Nat.zero_mul, Nat.shiftRight_zero, Nat.add_zero]
      have hp : ((ap &&& laneMask Wa : Nat) : Int) * (k : Int) = ((zp &&& laneMask Wz : Nat) : Int) := by exact_mod_cast h.1.1
      have hm : ((am &&& laneMask Wa : Nat) : Int) * (k : Int) = ((zm &&& laneMask Wz : Nat) : Int) := by exact_mod_cast h.1.2
      linarith
    | succ m =>
      have ih := checkMulIdxW_sound Wa Wz n (k + 1) _ _ _ _ h.2 m (by omega)
      rw [show k + (m + 1) = k + 1 + m by omega]
      simpa only [laneInt, lane_shiftRight] using ih

theorem checkWiden_sound (Wa Wb : Nat) :
    ∀ (n x y : Nat), checkWiden Wa Wb (laneMask Wa) (laneMask Wb) n x y = true →
      ∀ j < n, lane Wb y j = lane Wa x j
  | 0, _, _, _, j, hj => by omega
  | n + 1, x, y, h, j, hj => by
    simp only [checkWiden, Bool.and_eq_true, beq_iff_eq] at h
    cases j with
    | zero => simp [lane, h.1.symm]
    | succ m =>
      have ih := checkWiden_sound Wa Wb n _ _ h.2 m (by omega)
      simpa only [lane_shiftRight] using ih

theorem checkEserStream_sound (W P p2 tol alStepP alStepM twoBeP twoBeM : Nat) :
    ∀ (n : Nat) (idx : Int) (e0p e0m e1p e1m e2p e2m : Nat),
      checkEserStream W (laneMask W) P p2 tol alStepP alStepM twoBeP twoBeM n idx e0p e0m e1p e1m e2p e2m = true →
      ∀ j < n,
        |((idx + j) * ((alStepP : Int) - alStepM)) * laneInt W e1p e1m j
          + ((twoBeP : Int) - twoBeM) * laneInt W e0p e0m j
          - (p2 : Int) * laneInt W e2p e2m j * (2 ^ P : Int)| ≤ tol
  | 0, _, _, _, _, _, _, _, _, j, hj => by omega
  | n + 1, idx, e0p, e0m, e1p, e1m, e2p, e2m, h, j, hj => by
    simp only [checkEserStream, Bool.and_eq_true] at h
    cases j with
    | zero =>
      have habs := abs_nat_sub_le h.1
      unfold laneInt lane; simp only [Nat.zero_mul, Nat.shiftRight_zero, Nat.cast_zero, add_zero]
      by_cases hidx : 0 ≤ idx
      · simp only [hidx, ↓reduceIte] at habs
        have hk : (idx.natAbs : Int) = idx := Int.natAbs_of_nonneg hidx
        simp only [Nat.shiftLeft_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hk] at habs
        convert habs using 2; ring
      · simp only [hidx, ↓reduceIte] at habs
        have hk : (idx.natAbs : Int) = -idx := Int.ofNat_natAbs_of_nonpos (by omega)
        simp only [Nat.shiftLeft_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hk] at habs
        convert habs using 2; ring
    | succ m =>
      have ih := checkEserStream_sound W P p2 tol alStepP alStepM twoBeP twoBeM n (idx + 1) _ _ _ _ _ _ h.2 m (by omega)
      rw [show idx + ((m + 1 : Nat) : Int) = idx + 1 + (m : Int) by omega]
      simpa only [laneInt, lane_shiftRight] using ih

theorem quad_rec_err {α : Type*} [NormedField α] {N : ℕ} {d d' y y' : ℕ → α} {w w' : α} {e0 ew tol : ℝ}
    (he0 : 0 ≤ e0) (hew : 0 ≤ ew) (htol : 0 ≤ tol)
    (hw : ‖w‖ ≤ 1) (hd_norm : ∀ j ≤ N, ‖d j‖ ≤ 1) (hy_norm : ∀ j ≤ N, ‖y j‖ ≤ 1)
    (hd0 : ‖d' 0 - d 0‖ ≤ e0) (hww : ‖w' - w‖ ≤ ew)
    (hy0 : ‖y' 0 - y 0‖ ≤ e0)
    (hd_step : ∀ j < N, d (j + 1) = d j * w)
    (hy_step : ∀ j < N, y (j + 1) = y j * d j)
    (hd_chk : ∀ j < N, ‖d' (j + 1) - d' j * w'‖ ≤ tol)
    (hy_chk : ∀ j < N, ‖y' (j + 1) - y' j * d' j‖ ≤ tol)
    (hsmall : e0 + (N : ℝ) * (2 * ew + tol) ≤ 1)
    (hsmall_y : e0 + (N : ℝ) * (2 * (e0 + (N : ℝ) * (2 * ew + tol)) + tol) ≤ 1) :
    (∀ j ≤ N, ‖d' j - d j‖ ≤ e0 + (j : ℝ) * (2 * ew + tol)) ∧
    (∀ j ≤ N, ‖y' j - y j‖ ≤ e0 + (j : ℝ) * (2 * (e0 + (N : ℝ) * (2 * ew + tol)) + tol)) := by
  have hd_all : ∀ j ≤ N, ‖d' j - d j‖ ≤ e0 + (j : ℝ) * (2 * ew + tol) := by
    intro j
    induction j with
    | zero => intro _; simpa using hd0
    | succ m ih =>
      intro hm
      have ihm := ih (by omega)
      have hdm_b : ‖d' m‖ ≤ 2 := by
        have h1 : ‖d' m‖ ≤ ‖d m‖ + ‖d' m - d m‖ := by
          simpa [sub_add_cancel] using norm_add_le (d m) (d' m - d m)
        have h2 : (m : ℝ) ≤ N := by exact_mod_cast (show m ≤ N by omega)
        have h3 := hd_norm m (by omega)
        nlinarith
      rw [hd_step m (by omega)]
      have htri : d' (m + 1) - d m * w = (d' (m + 1) - d' m * w') + d' m * (w' - w) + (d' m - d m) * w := by ring
      rw [htri]
      calc ‖(d' (m + 1) - d' m * w') + d' m * (w' - w) + (d' m - d m) * w‖
          ≤ ‖d' (m + 1) - d' m * w'‖ + ‖d' m * (w' - w)‖ + ‖(d' m - d m) * w‖ :=
            (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
        _ ≤ tol + 2 * ew + ‖d' m - d m‖ := by
            rw [norm_mul, norm_mul]
            have := mul_le_mul hdm_b hww (norm_nonneg _) (by norm_num)
            have := mul_le_mul_of_nonneg_left hw (norm_nonneg (d' m - d m))
            linarith [hd_chk m (by omega)]
        _ ≤ e0 + ((m + 1 : ℕ) : ℝ) * (2 * ew + tol) := by push_cast; linarith
  refine ⟨hd_all, ?_⟩
  set ed := e0 + (N : ℝ) * (2 * ew + tol)
  intro j
  induction j with
  | zero => intro _; simpa using hy0
  | succ m ih =>
    intro hm
    have ihm := ih (by omega)
    have hdm := hd_all m (by omega)
    have hm_le : (m : ℝ) ≤ N := by exact_mod_cast (show m ≤ N by omega)
    have hdm_ed : ‖d' m - d m‖ ≤ ed := by nlinarith
    have hed0 : 0 ≤ ed := by nlinarith
    have hym_ok : ‖y' m‖ ≤ 2 := by
      have h1 : ‖y' m‖ ≤ ‖y m‖ + ‖y' m - y m‖ := by
        simpa [sub_add_cancel] using norm_add_le (y m) (y' m - y m)
      have h3 := hy_norm m (by omega)
      nlinarith
    rw [hy_step m (by omega)]
    have htri : y' (m + 1) - y m * d m = (y' (m + 1) - y' m * d' m) + y' m * (d' m - d m) + (y' m - y m) * d m := by ring
    rw [htri]
    calc ‖(y' (m + 1) - y' m * d' m) + y' m * (d' m - d m) + (y' m - y m) * d m‖
        ≤ ‖y' (m + 1) - y' m * d' m‖ + ‖y' m * (d' m - d m)‖ + ‖(y' m - y m) * d m‖ :=
          (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
      _ ≤ tol + 2 * ed + ‖y' m - y m‖ := by
          rw [norm_mul, norm_mul]
          have := mul_le_mul hym_ok hdm_ed (norm_nonneg _) (by norm_num)
          have := mul_le_mul_of_nonneg_left (hd_norm m (by omega)) (norm_nonneg (y' m - y m))
          linarith [hy_chk m (by omega)]
      _ ≤ e0 + ((m + 1 : ℕ) : ℝ) * (2 * ed + tol) := by push_cast; linarith

end SignUnc.Swar
