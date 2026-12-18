module


public import SUCert.SwarBaseCore
public import SignUnc.SwarSpatial

@[expose] public section

namespace SignUnc.Swar

open Finset BigOperators Real Complex SignUnc SignUnc.Chk Ival.Ball


lemma sumSignedAux_eq (W : Nat) :
    ∀ (n xp xm : Nat) (acc : Int),
      sumSignedAux W (laneMask W) n xp xm acc = acc + ∑ k ∈ range n, laneInt W xp xm k
  | 0, _, _, acc => by simp [sumSignedAux]
  | n + 1, xp, xm, acc => by
    simp only [sumSignedAux, sumSignedAux_eq W n (xp >>> W) (xm >>> W), Finset.sum_range_succ']
    have h0 : ((xp &&& laneMask W : Nat) : Int) - ((xm &&& laneMask W : Nat) : Int) = laneInt W xp xm 0 := by
      simp [laneInt, lane]
    simp_rw [show ∀ k, laneInt W (xp >>> W) (xm >>> W) k = laneInt W xp xm (k + 1) from fun k => by
      simp [laneInt, lane_shiftRight]]
    rw [h0]; omega

lemma sumSigned_eq (W n xp xm : Nat) :
    sumSigned W n xp xm = ∑ k ∈ range n, laneInt W xp xm k := by
  unfold sumSigned; rw [sumSignedAux_eq]; simp

lemma dotStrideAux_eq (W stride : Nat) :
    ∀ (n cp cm phi : Nat) (acc : Int),
      dotStrideAux W (laneMask W) (stride * W) n cp cm phi acc =
        acc + ∑ k ∈ range n, laneInt W cp cm k * (lane W phi (k * stride) : Int)
  | 0, _, _, _, acc => by simp [dotStrideAux]
  | n + 1, cp, cm, phi, acc => by
    simp only [dotStrideAux, dotStrideAux_eq W stride n (cp >>> W) (cm >>> W) (phi >>> (stride * W)),
      Finset.sum_range_succ']
    have h0c : ((cp &&& laneMask W : Nat) : Int) - ((cm &&& laneMask W : Nat) : Int) = laneInt W cp cm 0 := by
      simp [laneInt, lane]
    have h0p : ((phi &&& laneMask W : Nat) : Int) = (lane W phi (0 * stride) : Int) := by
      simp [lane]
    simp_rw [show ∀ k, laneInt W (cp >>> W) (cm >>> W) k = laneInt W cp cm (k + 1) from fun k => by
      simp [laneInt, lane_shiftRight]]
    simp_rw [show ∀ k, lane W (phi >>> (stride * W)) (k * stride) = lane W phi ((k + 1) * stride) from fun k => by
      rw [lane_shiftRight_mul]; congr 1; ring]
    rw [h0c, h0p]; ring

lemma dotStride_eq (W stride n cp cm phi : Nat) :
    dotStride W stride n cp cm phi = ∑ k ∈ range n, laneInt W cp cm k * (lane W phi (k * stride) : Int) := by
  unfold dotStride; rw [dotStrideAux_eq]; simp

lemma ballNear64_sound {x : ℝ} {m : Int} {r : Nat} {ob : Option Ival.Ball}
    (hmem : ∀ v, ob = some v → mem 80 x v) (h : ballNear64 m r ob = true) :
    |(m : ℝ) / 2 ^ 64 - x| ≤ (r : ℝ) / 2 ^ 64 := by
  cases ob with
  | none => simp [ballNear64] at h
  | some v =>
    simp only [ballNear64, decide_eq_true_eq] at h
    have hv := hmem v rfl
    unfold mem at hv
    have hd : |(v.m : ℝ) - (m : ℝ) * 2 ^ 16| + (v.r : ℝ) ≤ (r : ℝ) * 2 ^ 16 := by
      have h1 : (((((v.m - m * (1 <<< 16 : Nat)).natAbs + v.r : Nat) : ℝ))) ≤ (((r * (1 <<< 16) : Nat) : ℝ)) := by
        exact_mod_cast h
      rw [Nat.cast_add, Nat.cast_natAbs, Int.cast_abs, Int.cast_sub, Int.cast_mul, Nat.cast_mul] at h1
      have hs1 : (((1 <<< 16 : Nat) : Int) : ℝ) = 2 ^ 16 := by norm_num
      have hs2 : ((1 <<< 16 : Nat) : ℝ) = 2 ^ 16 := by norm_num
      rwa [hs1, hs2] at h1
    rw [show (m : ℝ) / 2 ^ 64 - x = ((m : ℝ) * 2 ^ 16 - (v.m : ℝ)) / 2 ^ 80 + ((v.m : ℝ) / 2 ^ 80 - x) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 80), abs_sub_comm ((m : ℝ) * 2 ^ 16),
        abs_sub_comm ((v.m : ℝ) / 2 ^ 80)]
    have h2 : |(v.m : ℝ) - (m : ℝ) * 2 ^ 16| / 2 ^ 80 ≤ ((r : ℝ) * 2 ^ 16 - (v.r : ℝ)) / 2 ^ 80 := by
      refine div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith [show ((r : ℝ) * 2 ^ 16 - (v.r : ℝ)) / 2 ^ 80 + (v.r : ℝ) / 2 ^ 80 = (r : ℝ) / 2 ^ 64 by ring]

lemma ballLe64_sound {x : ℝ} {hi : Int} {ob : Option Ival.Ball}
    (hmem : ∀ v, ob = some v → mem 80 x v) (h : ballLe64 hi ob = true) :
    x ≤ (hi : ℝ) / 2 ^ 64 := by
  cases ob with
  | none => simp [ballLe64] at h
  | some v =>
    simp only [ballLe64, decide_eq_true_eq] at h
    have hv := (abs_le.mp (hmem v rfl)).2
    have h1 : (v.m : ℝ) + (v.r : ℝ) ≤ (hi : ℝ) * 2 ^ 16 := by
      have : ((v.m + (v.r : Int) : Int) : ℝ) ≤ ((hi * ((1 <<< 16 : Nat) : Int) : Int) : ℝ) := by exact_mod_cast h
      rw [shiftLeft_one_eq] at this; push_cast at this; norm_num at this ⊢; exact this
    linarith

lemma ballGe64_sound {x : ℝ} {lo : Int} {ob : Option Ival.Ball}
    (hmem : ∀ v, ob = some v → mem 80 x v) (h : ballGe64 lo ob = true) :
    (lo : ℝ) / 2 ^ 64 ≤ x := by
  cases ob with
  | none => simp [ballGe64] at h
  | some v =>
    simp only [ballGe64, decide_eq_true_eq] at h
    have hv := (abs_le.mp (hmem v rfl)).1
    have h1 : (lo : ℝ) * 2 ^ 16 ≤ (v.m : ℝ) - (v.r : ℝ) := by
      have : ((lo * ((1 <<< 16 : Nat) : Int) : Int) : ℝ) ≤ ((v.m - (v.r : Int) : Int) : ℝ) := by exact_mod_cast h
      rw [shiftLeft_one_eq] at this; push_cast at this; norm_num at this ⊢; exact this
    linarith

lemma ballLeRat_sound {x : ℝ} {num : Int} {den : Nat} {ob : Option Ival.Ball}
    (hden : 0 < den) (hmem : ∀ v, ob = some v → mem 80 x v) (h : ballLeRat num den ob = true) :
    x ≤ (num : ℝ) / den := by
  cases ob with
  | none => simp [ballLeRat] at h
  | some v =>
    simp only [ballLeRat, decide_eq_true_eq] at h
    have hv := (abs_le.mp (hmem v rfl)).2
    have hdenR : (0 : ℝ) < den := by exact_mod_cast hden
    have h1 : ((v.m : ℝ) + (v.r : ℝ)) * (den : ℝ) ≤ (num : ℝ) * 2 ^ 80 := by
      have : (((v.m + (v.r : Int)) * (den : Int) : Int) : ℝ) ≤ ((num * ((1 <<< 80 : Nat) : Int) : Int) : ℝ) := by
        exact_mod_cast h
      rw [shiftLeft_one_eq] at this; push_cast at this; norm_num at this ⊢; exact this
    rw [le_div_iff₀ hdenR]; nlinarith


lemma scale_const_stream_sound {W P n tol cp cm zp zm xp xm : ℕ}
    {c δc δx Mc : ℝ} {x : ℕ → ℝ}
    (hchk : checkScaleConstW W W (laneMask W) (laneMask W) cp cm P tol n xp xm zp zm = true)
    (hc : |(((cp : ℤ) - cm : ℤ) : ℝ) / 2 ^ P - c| ≤ δc)
    (hMc : |c| ≤ Mc)
    (hx : ∀ j < n, |(laneInt W xp xm j : ℝ) / 2 ^ P - x j| ≤ δx)
    (hδc : 0 ≤ δc) (_hδx : 0 ≤ δx) :
    ∀ j < n,
      |(laneInt W zp zm j : ℝ) / 2 ^ P - c * x j| ≤
        (Mc + δc) * δx + δc * |x j| + (tol : ℝ) / 2 ^ (2 * P) := by
  have hs := checkScaleConstW_sound W W cp cm P tol n xp xm zp zm hchk
  have hP2 : (0 : ℝ) < 2 ^ (2 * P) := by positivity
  have hpow : (2 : ℝ) ^ (2 * P) = ((2 : ℝ) ^ P) ^ 2 := by rw [← pow_mul, mul_comm]
  intro j hj
  set c' : ℝ := (((cp : ℤ) - cm : ℤ) : ℝ) / 2 ^ P
  set x' : ℝ := (laneInt W xp xm j : ℝ) / 2 ^ P
  set z' : ℝ := (laneInt W zp zm j : ℝ) / 2 ^ P
  have hr := abs_int_cast_le (hs j hj); push_cast at hr
  have hrnd : |z' - c' * x'| ≤ (tol : ℝ) / 2 ^ (2 * P) := by
    rw [show z' - c' * x' = -((laneInt W xp xm j : ℝ) * ((cp : ℝ) - (cm : ℝ)) -
        (laneInt W zp zm j : ℝ) * 2 ^ P) / 2 ^ (2 * P) by
      dsimp [c', x', z']; push_cast; rw [hpow]; field_simp; ring,
      abs_div, abs_neg, abs_of_pos hP2]
    exact div_le_div_of_nonneg_right hr hP2.le
  have hc'_le : |c'| ≤ Mc + δc := by
    calc |c'| = |(c' - c) + c| := by ring_nf
      _ ≤ |c' - c| + |c| := abs_add_le _ _
      _ ≤ δc + Mc := add_le_add hc hMc
      _ = Mc + δc := add_comm _ _
  have hdiff : |c' * x' - c * x j| ≤ (Mc + δc) * δx + δc * |x j| := by
    rw [show c' * x' - c * x j = c' * (x' - x j) + (c' - c) * x j by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul hc'_le (hx j hj) (abs_nonneg _) (by linarith [abs_nonneg c]))
      (mul_le_mul_of_nonneg_right hc (abs_nonneg _))
  linarith [abs_sub_le z' (c' * x') (c * x j)]

lemma norm_sub_cexp_of_cos_sin {θ : ℝ} {cp cm sp sm P : ℕ} {δ : ℝ}
    (hc : |(((cp : ℤ) - cm : ℤ) : ℝ) / 2 ^ P - Real.cos θ| ≤ δ)
    (hs : |(((sp : ℤ) - sm : ℤ) : ℝ) / 2 ^ P - Real.sin θ| ≤ δ) :
    ‖((((cp : ℤ) - cm : ℤ) : ℝ) / 2 ^ P : ℝ) + ((((sp : ℤ) - sm : ℤ) : ℝ) / 2 ^ P : ℝ) * I -
      Complex.exp ((θ : ℂ) * I)‖ ≤ 2 * δ := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.exp_ofReal_mul_I]
  have hre : ((((cp : ℤ) - cm : ℤ) : ℝ) / 2 ^ P : ℂ) + ((((sp : ℤ) - sm : ℤ) : ℝ) / 2 ^ P : ℂ) * I -
      ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I) =
      (((((cp : ℤ) - cm : ℤ) : ℝ) / 2 ^ P - Real.cos θ : ℝ) : ℂ) +
      (((((sp : ℤ) - sm : ℤ) : ℝ) / 2 ^ P - Real.sin θ : ℝ) : ℂ) * I := by push_cast; ring
  have h1 := congrArg Complex.re hre
  have h2 := congrArg Complex.im hre
  simp only [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.add_re, Complex.ofReal_re,
    Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero, Complex.add_im, Complex.mul_I_im, zero_add] at h1 h2 ⊢
  rw [h1, h2]; linarith


lemma lane_sliceL_lt {W off n X B : ℕ} (h : ∀ j < n, lane W X (off + j) < 2 ^ B) (t : ℕ) :
    lane W (sliceL W off n X) t < 2 ^ B := by
  by_cases ht : t < n
  · rw [lane_sliceL W off n X t ht]; exact h t ht
  · have hlt : sliceL W off n X < 2 ^ (n * W) := by unfold sliceL; rw [and_laneMask]; exact Nat.mod_lt _ (by positivity)
    rw [lane_of_lt_pow hlt (by omega)]; positivity

private lemma list_map_lane_sum_le {W B : ℕ} (t : ℕ) :
    ∀ (L : List ℕ), (∀ X ∈ L, lane W X t < 2 ^ B) →
      (L.map (fun X => lane W X t)).sum ≤ L.length * 2 ^ B
  | [], _ => by simp
  | X :: xs, hB => by
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := hB X (by simp)
    have h2 := list_map_lane_sum_le t xs (fun Y hY => hB Y (by simp [hY]))
    linarith

lemma sum_list_lane {W B : ℕ} (hW : 0 < W) :
    ∀ (L : List ℕ), L.length * 2 ^ B < 2 ^ W →
      (∀ X ∈ L, ∀ t, lane W X t < 2 ^ B) →
      ∀ t, lane W L.sum t = (L.map (fun X => lane W X t)).sum
  | [], _, _, t => by simp [lane_zero]
  | X :: xs, hfit, hB, t => by
    simp only [List.length_cons, List.sum_cons, List.map_cons] at hfit ⊢
    have ih := sum_list_lane hW xs (by nlinarith [Nat.one_le_two_pow (n := B)]) (fun Y hY => hB Y (by simp [hY]))
    have hnc : ∀ m, lane W X m + lane W xs.sum m < 2 ^ W := by
      intro m; rw [ih m]
      have h1 := hB X (by simp) m
      have h2 := list_map_lane_sum_le (W := W) (B := B) m xs (fun Y hY => hB Y (by simp [hY]) m)
      nlinarith
    rw [lane_add_eq hW hnc t, ih t]

lemma sum_list_laneInt {W B : ℕ} (hW : 0 < W) (L : List (ℕ × ℕ))
    (hfit : L.length * 2 ^ B < 2 ^ W)
    (hB : ∀ pm ∈ L, ∀ t, lane W pm.1 t < 2 ^ B ∧ lane W pm.2 t < 2 ^ B) (t : ℕ) :
    laneInt W (L.map Prod.fst).sum (L.map Prod.snd).sum t =
      (L.map fun pm => laneInt W pm.1 pm.2 t).sum := by
  unfold laneInt
  rw [sum_list_lane hW (L.map Prod.fst) (by simpa using hfit)
        (fun X hX => by rcases List.mem_map.mp hX with ⟨pm, hp, rfl⟩; exact fun m => (hB pm hp m).1) t,
      sum_list_lane hW (L.map Prod.snd) (by simpa using hfit)
        (fun X hX => by rcases List.mem_map.mp hX with ⟨pm, hp, rfl⟩; exact fun m => (hB pm hp m).2) t]
  induction L with
  | nil => simp
  | cons pm xs ih =>
    have hih := ih (by simp only [List.length_cons] at hfit; nlinarith [Nat.one_le_two_pow (n := B)])
      (fun q hq => hB q (by simp [hq]))
    simp only [List.map_cons, List.sum_cons, Nat.cast_add] at hih ⊢; linarith


lemma zone_poly_split (m : ℕ) (B : ℕ → ℝ) (tf : ℝ) (fs : List (List (ℕ × ℕ) × List (ℕ × ℕ))) (t : ℕ) (u : ℝ) :
    ∑ i ∈ range (m + 1),
      ((B i + if i = 0 then tf else 0) * (2 : ℝ) ^ 64 +
        (fs.map fun f => ∑ q ∈ range (i + 1),
          (if q < f.1.length then (laneInt 80 (f.1.getD q (0, 0)).1 (f.1.getD q (0, 0)).2 t : ℝ) else 0) *
          (if i - q < f.2.length then (laneInt 80 (f.2.getD (i - q) (0, 0)).1 (f.2.getD (i - q) (0, 0)).2 t : ℝ) else 0)).sum) * u ^ i =
    (2 : ℝ) ^ 128 *
      ((∑ i ∈ range (m + 1), (B i / 2 ^ 64) * u ^ i) + tf / 2 ^ 64 +
        (fs.map fun f => ∑ i ∈ range (m + 1), (∑ q ∈ range (i + 1),
          (if q < f.1.length then (laneInt 80 (f.1.getD q (0, 0)).1 (f.1.getD q (0, 0)).2 t : ℝ) / 2 ^ 64 else 0) *
          (if i - q < f.2.length then (laneInt 80 (f.2.getD (i - q) (0, 0)).1 (f.2.getD (i - q) (0, 0)).2 t : ℝ) / 2 ^ 64 else 0)) * u ^ i).sum) := by
  have hfs : ∀ (L : List (List (ℕ × ℕ) × List (ℕ × ℕ))),
      ∑ i ∈ range (m + 1), (L.map fun f => ∑ q ∈ range (i + 1),
        (if q < f.1.length then (laneInt 80 (f.1.getD q (0, 0)).1 (f.1.getD q (0, 0)).2 t : ℝ) else 0) *
        (if i - q < f.2.length then (laneInt 80 (f.2.getD (i - q) (0, 0)).1 (f.2.getD (i - q) (0, 0)).2 t : ℝ) else 0)).sum * u ^ i =
      (2 : ℝ) ^ 128 * (L.map fun f => ∑ i ∈ range (m + 1), (∑ q ∈ range (i + 1),
        (if q < f.1.length then (laneInt 80 (f.1.getD q (0, 0)).1 (f.1.getD q (0, 0)).2 t : ℝ) / 2 ^ 64 else 0) *
        (if i - q < f.2.length then (laneInt 80 (f.2.getD (i - q) (0, 0)).1 (f.2.getD (i - q) (0, 0)).2 t : ℝ) / 2 ^ 64 else 0)) * u ^ i).sum := by
    intro L; induction L with
    | nil => simp
    | cons f rest ih =>
      simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib, ih, mul_add]
      congr 1; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_assoc, Finset.mul_sum]
      refine congrArg (· * u ^ i) (Finset.sum_congr rfl fun q _ => ?_)
      split_ifs <;> ring
  simp only [add_mul, Finset.sum_add_distrib, hfs fs, mul_add]
  congr 1; congr 1
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
  · rw [Finset.sum_eq_single 0]
    · simp; ring
    · intro i _ hi; simp [hi]
    · intro hc; exact absurd (Finset.mem_range.mpr (by omega)) hc

theorem fourier_group_prod_err {G : SGroup} {m mE mT Q M j t : ℕ} {η δE_tot δT_tot L1 Emax : ℝ}
    {Ep Em Tp Tm : ℕ → ℕ} {Ebd Tbd : ℕ → ℝ} {u : ℝ}
    (hu : |u| ≤ 1) (hδE : 0 ≤ δE_tot) (hδT : 0 ≤ δT_tot) (hEmax : 0 ≤ Emax)
    (hL1 : ∑ k ∈ range G.len, |G.cR k| ≤ L1)
    (henv : |2 / Real.sqrt G.aR * Real.exp (-π * ((j : ℝ) / Q + η * u) ^ 2 / G.aR) -
        ∑ q ∈ range (mE + 1), (laneInt 80 (Ep q) (Em q) t : ℝ) / 2 ^ 64 * u ^ q| ≤ δE_tot)
    (htrig : |∑ k ∈ range G.len, G.cR k * Real.cos (2 * π * G.sR k * ((j : ℝ) / Q + η * u)) -
        ∑ r ∈ range (mT + 1), (laneInt 80 (Tp r) (Tm r) (j % M) : ℝ) / 2 ^ 64 * u ^ r| ≤ δT_tot)
    (hEb : ∀ q ≤ mE, |(laneInt 80 (Ep q) (Em q) t : ℝ) / 2 ^ 64| ≤ Ebd q)
    (hTb : ∀ r ≤ mT, |(laneInt 80 (Tp r) (Tm r) (j % M) : ℝ) / 2 ^ 64| ≤ Tbd r)
    (hEs : ∑ q ∈ range (mE + 1), Ebd q ≤ Emax) :
    |G.fourier ((j : ℝ) / Q + η * u) -
      ∑ i ∈ range (m + 1), (∑ q ∈ range (i + 1),
        (if q < mE + 1 then (laneInt 80 (Ep q) (Em q) t : ℝ) / 2 ^ 64 else 0) *
        (if i - q < mT + 1 then (laneInt 80 (Tp (i - q)) (Tm (i - q)) (j % M) : ℝ) / 2 ^ 64 else 0)) * u ^ i| ≤
    δE_tot * L1 + Emax * δT_tot +
      ∑ q ∈ range (mE + 1), ∑ r ∈ range (mT + 1), if m < q + r then Ebd q * Tbd r else 0 := by
  have hfg : G.fourier ((j : ℝ) / Q + η * u) =
      (2 / Real.sqrt G.aR * Real.exp (-π * ((j : ℝ) / Q + η * u) ^ 2 / G.aR)) *
      (∑ k ∈ range G.len, G.cR k * Real.cos (2 * π * G.sR k * ((j : ℝ) / Q + η * u))) := by
    unfold SGroup.fourier gbh; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
  have hH : |∑ k ∈ range G.len, G.cR k * Real.cos (2 * π * G.sR k * ((j : ℝ) / Q + η * u))| ≤ L1 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ k ∈ range G.len, |G.cR k| := Finset.sum_le_sum fun k _ => by
          rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
      _ ≤ L1 := hL1
  have hEp : |∑ q ∈ range (mE + 1), (laneInt 80 (Ep q) (Em q) t : ℝ) / 2 ^ 64 * u ^ q| ≤ Emax := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ q ∈ range (mE + 1), Ebd q := Finset.sum_le_sum fun q hq => by
          rw [abs_mul, abs_pow]
          exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hu)).trans
            (hEb q (by have := Finset.mem_range.mp hq; omega))
      _ ≤ Emax := hEs
  rw [hfg]
  refine (fourier_prod_err hu hδE hδT hEmax henv htrig hH hEp).trans ?_
  gcongr with q hq r hr
  split_ifs
  · exact mul_le_mul (hEb q (by have := Finset.mem_range.mp hq; omega))
      (hTb r (by have := Finset.mem_range.mp hr; omega)) (abs_nonneg _)
      ((abs_nonneg _).trans (hEb q (by have := Finset.mem_range.mp hq; omega)))
  · exact le_rfl

lemma g0_head_of_dot {G : SGroup} {Q stride kCut phi : ℕ} {δφ L1h : ℝ}
    (hk0 : G.k0 = 0) (hQs : stride * G.sd = Q) (hQ : 0 < Q) (hsd : 0 < G.sd)
    (hL1h : ∑ k ∈ range kCut, |G.cR k| ≤ L1h) (hδφ : 0 ≤ δφ)
    (hphi : ∀ k < kCut, |(lane 80 phi (k * stride) : ℝ) / 2 ^ 64 - Real.exp (-π * G.aR * ((k * stride : ℕ) : ℝ) / Q * ((k * stride : ℕ) : ℝ) / Q)| ≤ δφ) :
    ∑ k ∈ range kCut, 2 * G.cR k * Real.exp (-π * G.aR * (G.sR k) ^ 2) ≤
      2 * ((dotStride 80 stride kCut G.cp G.cm phi : ℝ) / 2 ^ 112 + L1h * δφ) := by
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hstR : (0 : ℝ) < stride := Nat.cast_pos.mpr (Nat.pos_of_mul_pos_right (hQs.symm ▸ hQ))
  have hsdR : (0 : ℝ) < G.sd := by exact_mod_cast hsd
  have hdot : (dotStride 80 stride kCut G.cp G.cm phi : ℝ) / 2 ^ 112 =
      ∑ k ∈ range kCut, G.cR k * ((lane 80 phi (k * stride) : ℝ) / 2 ^ 64) := by
    rw [dotStride_eq]; push_cast; rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => by unfold SGroup.cR; ring
  rw [hdot, show ∑ k ∈ range kCut, 2 * G.cR k * Real.exp (-π * G.aR * (G.sR k) ^ 2) =
      2 * ∑ k ∈ range kCut, G.cR k * Real.exp (-π * G.aR * (G.sR k) ^ 2) by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hdiff : ∑ k ∈ range kCut, G.cR k * Real.exp (-π * G.aR * (G.sR k) ^ 2) -
      ∑ k ∈ range kCut, G.cR k * ((lane 80 phi (k * stride) : ℝ) / 2 ^ 64) ≤ L1h * δφ := by
    rw [← Finset.sum_sub_distrib]
    refine (le_abs_self _).trans ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
    calc _ ≤ ∑ k ∈ range kCut, |G.cR k| * δφ := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [← mul_sub, abs_mul, abs_sub_comm]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hs : G.sR k = ((k * stride : ℕ) : ℝ) / Q := by
            simp only [SGroup.sR, hk0, Nat.zero_add, ← hQs, Nat.cast_mul]; field_simp
          have hp := hphi k (Finset.mem_range.mp hk)
          rwa [show -π * G.aR * ((k * stride : ℕ) : ℝ) / Q * ((k * stride : ℕ) : ℝ) / Q =
              -π * G.aR * (G.sR k) ^ 2 by rw [hs]; ring] at hp
      _ = (∑ k ∈ range kCut, |G.cR k|) * δφ := (Finset.sum_mul _ _ _).symm
      _ ≤ L1h * δφ := mul_le_mul_of_nonneg_right hL1h hδφ
  linarith

lemma tail_floor_lower {aT sT cT η δtf : ℝ} {Q j jT tf t : ℕ} {u : ℝ}
    (haT : 0 ≤ aT) (hcT : 0 ≤ cT) (hQ : 0 < Q) (hη : 0 ≤ η) (hηQ : η ≤ (1 : ℝ) / Q)
    (hu : |u| ≤ 1) (hsT : sT = (jT : ℝ) / Q)
    (htf : |(lane 80 tf t : ℝ) / 2 ^ 64 - cT * Real.exp (-π * aT * ((((((j : ℤ) - jT).natAbs + 1 : ℕ) : ℝ) / Q) ^ 2))| ≤ δtf) :
    (lane 80 tf t : ℝ) / 2 ^ 64 - δtf ≤ cT * gb aT sT ((j : ℝ) / Q + η * u) := by
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hd : |(j : ℝ) / Q + η * u - sT| ≤ ((((j : ℤ) - jT).natAbs + 1 : ℕ) : ℝ) / Q := by
    rw [hsT, show (j : ℝ) / Q + η * u - (jT : ℝ) / Q = ((j : ℝ) - jT) / Q + η * u by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_of_pos hQR, abs_mul, abs_of_nonneg hη]
    have h1 : |(j : ℝ) - jT| = (((j : ℤ) - jT).natAbs : ℝ) := by
      rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    have h2 : η * |u| ≤ (1 : ℝ) / Q := (mul_le_of_le_one_right hη hu).trans hηQ
    rw [h1, Nat.cast_add, Nat.cast_one, add_div]; linarith
  have hsq : ((j : ℝ) / Q + η * u - sT) ^ 2 ≤ ((((j : ℤ) - jT).natAbs + 1 : ℕ) : ℝ) ^ 2 / Q ^ 2 := by
    rw [← sq_abs ((j : ℝ) / Q + η * u - sT), ← div_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hd 2
  have hexp : Real.exp (-π * aT * (((((j : ℤ) - jT).natAbs + 1 : ℕ) : ℝ) / Q) ^ 2) ≤
      Real.exp (-π * aT * ((j : ℝ) / Q + η * u - sT) ^ 2) := by
    apply Real.exp_le_exp.mpr; rw [div_pow]
    have : 0 ≤ π * aT := by positivity
    nlinarith
  have hgb : Real.exp (-π * aT * ((j : ℝ) / Q + η * u - sT) ^ 2) ≤ gb aT sT ((j : ℝ) / Q + η * u) := by
    unfold gb; linarith [Real.exp_pos (-π * aT * ((j : ℝ) / Q + η * u + sT) ^ 2)]
  have hlo := (abs_le.mp htf).2
  nlinarith

end SignUnc.Swar
