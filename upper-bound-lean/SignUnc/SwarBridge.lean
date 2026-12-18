module


public import SignUnc.SwarAnalytic

@[expose] public section

namespace SignUnc.Swar

open Finset BigOperators Real Complex SignUnc SignUnc.Chk Ival.Ball


lemma peval_eq_sum (l : List ℤ) (u : ℝ) :
    peval l u = ∑ i ∈ range l.length, (l.getD i 0 : ℝ) * u ^ i := by
  induction l with
  | nil => simp
  | cons c cs ih =>
    simp only [peval_cons, List.length_cons, ih]
    rw [sum_range_succ', mul_sum]
    simp only [List.getD_cons_zero, List.getD_cons_succ, pow_zero, mul_one]
    rw [add_comm]; congr 1
    refine sum_congr rfl fun i _ => by ring

lemma addPolyScaled_length (e : ℤ) : ∀ (ts acc : List ℤ), (addPolyScaled e ts acc).length = acc.length
  | [], acc => rfl
  | _ :: _, [] => rfl
  | _ :: ts, _ :: acc => by simp [addPolyScaled, addPolyScaled_length e ts acc]

lemma addPolyScaled_getD (e : ℤ) : ∀ (ts acc : List ℤ) (i : ℕ),
    i < acc.length →
    (addPolyScaled e ts acc).getD i 0 = acc.getD i 0 + e * ts.getD i 0
  | [], acc, i, _ => by simp [addPolyScaled]
  | _ :: _, [], i, hi => by simp at hi
  | t :: ts, a :: acc, 0, _ => by simp [addPolyScaled]
  | t :: ts, a :: acc, i + 1, hi => by
    simp only [addPolyScaled, List.getD_cons_succ]
    exact addPolyScaled_getD e ts acc i (by simp at hi; omega)

lemma addPolyProd_length : ∀ (es ts acc : List ℤ), (addPolyProd es ts acc).length = acc.length
  | [], _, acc => rfl
  | _ :: _, _, [] => rfl
  | e :: es, ts, a :: acc => by
    unfold addPolyProd
    cases h : addPolyScaled e ts (a :: acc) with
    | nil =>
      have := addPolyScaled_length e ts (a :: acc)
      rw [h] at this; simp at this
    | cons a' as' =>
      have hl := addPolyScaled_length e ts (a :: acc)
      rw [h, List.length_cons, List.length_cons] at hl
      simp only [List.length_cons, addPolyProd_length es ts as']
      omega

lemma addPolyProd_getD : ∀ (es ts acc : List ℤ) (i : ℕ),
    i < acc.length →
    (addPolyProd es ts acc).getD i 0 =
      acc.getD i 0 + ∑ q ∈ range (i + 1), es.getD q 0 * ts.getD (i - q) 0
  | [], _, acc, i, _ => by simp [addPolyProd]
  | _ :: _, _, [], i, hi => by simp at hi
  | e :: es, ts, a :: acc, i, hi => by
    unfold addPolyProd
    cases h : addPolyScaled e ts (a :: acc) with
    | nil =>
      have := addPolyScaled_length e ts (a :: acc); rw [h] at this; simp at this
    | cons a' as' =>
      have hl := addPolyScaled_length e ts (a :: acc)
      rw [h, List.length_cons, List.length_cons] at hl
      have has'_len : as'.length = acc.length := by omega
      cases i with
      | zero =>
        rw [show (a' :: addPolyProd es ts as').getD 0 0 = a' from rfl,
            show (a :: acc).getD 0 0 = a from rfl, Finset.range_one, Finset.sum_singleton,
            Nat.sub_zero, show (e :: es).getD 0 0 = e from rfl]
        have h0 := addPolyScaled_getD e ts (a :: acc) 0 (by simp)
        rw [h] at h0; exact h0
      | succ k =>
        simp only [List.getD_cons_succ]
        rw [addPolyProd_getD es ts as' k (by simp at hi; omega)]
        have hk := addPolyScaled_getD e ts (a :: acc) (k + 1) hi
        rw [h] at hk; simp only [List.getD_cons_succ] at hk
        rw [hk, Finset.sum_range_succ' (fun q => (e :: es).getD q 0 * ts.getD (k + 1 - q) 0)]
        simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
        ring

lemma addPolyProdList_length (fs : List (List ℤ × List ℤ)) (acc : List ℤ) :
    (addPolyProdList fs acc).length = acc.length := by
  induction fs generalizing acc with
  | nil => rfl
  | cons f fs ih => simp [addPolyProdList, ih, addPolyProd_length]

lemma addPolyProdList_getD (fs : List (List ℤ × List ℤ)) (acc : List ℤ) (i : ℕ) (hi : i < acc.length) :
    (addPolyProdList fs acc).getD i 0 =
      acc.getD i 0 + (fs.map fun f => ∑ q ∈ range (i + 1), f.1.getD q 0 * f.2.getD (i - q) 0).sum := by
  induction fs generalizing acc with
  | nil => simp [addPolyProdList]
  | cons f fs ih =>
    simp only [addPolyProdList, List.map_cons, List.sum_cons]
    rw [ih (addPolyProd f.1 f.2 acc) (by rwa [addPolyProd_length]), addPolyProd_getD f.1 f.2 acc i hi]
    ring


lemma headInt_eq (W Xp Xm : Nat) : headInt (laneMask W) Xp Xm = laneInt W Xp Xm 0 := by
  simp [headInt, laneInt, lane]

theorem checkZoneShard_sound (W K fuel : Nat) :
    ∀ (n : Nat) (bs : List (Nat × Nat)) (tf : Nat)
      (fs : List (List (Nat × Nat) × List (Nat × Nat))),
      checkZoneShard W (laneMask W) K fuel n bs tf fs = true →
      ∀ j < n, ∀ {u : ℝ}, |u| ≤ 1 →
        (K : ℝ) < ∑ i ∈ range bs.length,
          (((((laneInt W (bs.getD i (0, 0)).1 (bs.getD i (0, 0)).2 j +
              (if i = 0 then (lane W tf j : ℤ) else 0)) * ((2 ^ 64 : ℕ) : ℤ) +
            (fs.map (fun f => ∑ q ∈ range (i + 1),
              (if q < f.1.length then laneInt W (f.1.getD q (0, 0)).1 (f.1.getD q (0, 0)).2 j else 0) *
              (if i - q < f.2.length then laneInt W (f.2.getD (i - q) (0, 0)).1 (f.2.getD (i - q) (0, 0)).2 j else 0))).sum) : ℤ) : ℝ) * u ^ i)
  | 0, _, _, _, _, j, hj, _, _ => by omega
  | n + 1, bs, tf, fs, h, j, hj, u, hu => by
    simp only [checkZoneShard, Bool.and_eq_true] at h
    cases j with
    | zero =>
      have hp := polyCheck_sound fuel _ K h.1 hu
      rw [peval_eq_sum] at hp
      let b0 := bs.map fun pm => headInt (laneMask W) pm.1 pm.2
      let tf0 : ℤ := ((tf &&& laneMask W : ℕ) : ℤ)
      let init : List ℤ := match b0 with
        | [] => []
        | c0 :: cs => ((c0 + tf0) * (2 ^ 64 : ℕ)) :: cs.map (· * (2 ^ 64 : ℕ))
      let fvals : List (List ℤ × List ℤ) := fs.map fun f =>
        (f.1.map (fun pm => headInt (laneMask W) pm.1 pm.2), f.2.map (fun pm => headInt (laneMask W) pm.1 pm.2))
      have hilen : init.length = bs.length := by
        cases bs with
        | nil => rfl
        | cons _ cs => simp [init, b0]
      have hglen : (addPolyProdList fvals init).length = bs.length := by
        rw [addPolyProdList_length, hilen]
      have hp' : (K : ℝ) < ∑ i ∈ range bs.length, ((addPolyProdList fvals init).getD i 0 : ℝ) * u ^ i := by
        rw [← hglen]; exact hp
      refine hp'.trans_eq (Finset.sum_congr rfl fun i hi => ?_)
      have hi' : i < bs.length := Finset.mem_range.mp hi
      rw [addPolyProdList_getD fvals init i (by omega)]
      congr 1; norm_cast; congr 1
      · cases bs with
        | nil => simp at hi'
        | cons b bs' =>
          cases i with
          | zero => simp [init, b0, tf0, headInt_eq, lane]
          | succ k => simp [init, b0, headInt_eq, List.getD_eq_getElem?_getD,
              show k < bs'.length by simp at hi'; omega]
      · simp only [fvals, List.map_map]
        apply congrArg List.sum; refine List.map_congr_left fun f _ => Finset.sum_congr rfl fun q _ => ?_
        dsimp only
        have hget : ∀ (L : List (Nat × Nat)) (idx : ℕ),
            (L.map fun pm => headInt (laneMask W) pm.1 pm.2).getD idx 0 =
              if idx < L.length then laneInt W (L.getD idx (0, 0)).1 (L.getD idx (0, 0)).2 0 else 0 := by
          intro L idx
          by_cases hix : idx < L.length
          · simp [hix, List.getD_eq_getElem?_getD, headInt_eq]
          · simp [hix, List.getD_eq_getElem?_getD]
        rw [hget, hget]
    | succ m =>
      have ih := checkZoneShard_sound W K fuel n _ _ _ h.2 m (by omega) hu
      simp only [List.length_map] at ih
      refine ih.trans_eq (Finset.sum_congr rfl fun i hi => ?_)
      have hi' : i < bs.length := Finset.mem_range.mp hi
      have hsh : ∀ (L : List (Nat × Nat)) (idx : ℕ), idx < L.length →
          laneInt W ((L.map fun pm => (pm.1 >>> W, pm.2 >>> W)).getD idx (0, 0)).1
            ((L.map fun pm => (pm.1 >>> W, pm.2 >>> W)).getD idx (0, 0)).2 m =
          laneInt W (L.getD idx (0, 0)).1 (L.getD idx (0, 0)).2 (m + 1) := by
        intro L idx hix
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hix, laneInt, lane_shiftRight]
      rw [hsh bs i hi', lane_shiftRight, List.map_map]
      congr 1; apply congrArg (Int.cast : ℤ → ℝ); congr 1; apply congrArg List.sum
      refine List.map_congr_left fun f _ => ?_
      simp only [Function.comp_apply, List.length_map]
      refine Finset.sum_congr rfl fun q _ => ?_
      congr 1
      · split_ifs with hq
        · exact hsh f.1 q hq
        · rfl
      · split_ifs with hr
        · exact hsh f.2 (i - q) hr
        · rfl


lemma scatterSymAux_eq (Ws Wc stride mOff cShift mirMax : Nat) :
    ∀ (n idx x acc : Nat),
      scatterSymAux Ws Wc (laneMask Ws) stride mOff cShift mirMax n idx x acc =
        acc + ∑ k ∈ range n,
          ((lane Ws x k <<< cShift) * 2 ^ ((mOff + stride * (idx + k)) * Wc) +
            if idx + k ≤ mirMax ∧ stride * (idx + k) ≤ mOff then
              (lane Ws x k <<< cShift) * 2 ^ ((mOff - stride * (idx + k)) * Wc) else 0)
  | 0, _, _, acc => by simp [scatterSymAux]
  | n + 1, idx, x, acc => by
    simp only [scatterSymAux, Nat.shiftLeft_eq]
    rw [scatterSymAux_eq Ws Wc stride mOff cShift mirMax n (idx + 1) (x >>> Ws)]
    rw [Finset.sum_range_succ']
    have h0 : lane Ws x 0 = x &&& laneMask Ws := by simp [lane]
    have hrest : ∀ k, lane Ws (x >>> Ws) k = lane Ws x (k + 1) := lane_shiftRight Ws x
    have hidx : ∀ k, idx + 1 + k = idx + (k + 1) := fun k => by omega
    simp_rw [hrest, hidx]
    simp only [Nat.add_zero, h0, Nat.shiftLeft_eq, Bool.and_eq_true, decide_eq_true_eq]
    split_ifs <;> ring

lemma mirrorKerAux_eq (Ws Wc D : Nat) (odd : Bool) :
    ∀ (n d kp km ap am : Nat),
      (mirrorKerAux Ws Wc (laneMask Ws) D odd n d kp km ap am).1 =
        ap + ∑ k ∈ range n,
          (lane Ws kp k * 2 ^ ((D + (d + k)) * Wc) +
            if d + k = 0 then 0
            else (if odd then lane Ws km k else lane Ws kp k) * 2 ^ ((D - (d + k)) * Wc)) ∧
      (mirrorKerAux Ws Wc (laneMask Ws) D odd n d kp km ap am).2 =
        am + ∑ k ∈ range n,
          (lane Ws km k * 2 ^ ((D + (d + k)) * Wc) +
            if d + k = 0 then 0
            else (if odd then lane Ws kp k else lane Ws km k) * 2 ^ ((D - (d + k)) * Wc))
  | 0, _, _, _, ap, am => by simp [mirrorKerAux]
  | n + 1, d, kp, km, ap, am => by
    have h0p : lane Ws kp 0 = kp &&& laneMask Ws := by simp [lane]
    have h0m : lane Ws km 0 = km &&& laneMask Ws := by simp [lane]
    by_cases hd : d = 0
    · subst hd
      have ih := mirrorKerAux_eq Ws Wc D odd n 1 (kp >>> Ws) (km >>> Ws)
        (ap + ((kp &&& laneMask Ws) <<< ((D + 0) * Wc))) (am + ((km &&& laneMask Ws) <<< ((D + 0) * Wc)))
      have hidx : ∀ k : ℕ, 1 + k = k + 1 := fun k => by omega
      simp_rw [hidx] at ih
      simp only [mirrorKerAux, beq_self_eq_true, ↓reduceIte, Finset.sum_range_succ',
        lane_shiftRight, Nat.zero_add, add_zero, Nat.shiftLeft_eq] at ih ⊢
      rw [h0p, h0m]; exact ⟨by linarith [ih.1], by linarith [ih.2]⟩
    · have hdb : (d == 0) = false := beq_false_of_ne hd
      by_cases hodd : odd = true
      · subst hodd
        have ih := mirrorKerAux_eq Ws Wc D true n (d + 1) (kp >>> Ws) (km >>> Ws)
          (ap + ((kp &&& laneMask Ws) <<< ((D + d) * Wc)) + ((km &&& laneMask Ws) <<< ((D - d) * Wc)))
          (am + ((km &&& laneMask Ws) <<< ((D + d) * Wc)) + ((kp &&& laneMask Ws) <<< ((D - d) * Wc)))
        have hidx : ∀ k : ℕ, d + 1 + k = d + (k + 1) := fun k => by omega
        simp_rw [hidx] at ih
        simp only [mirrorKerAux, hdb, Bool.false_eq_true, ↓reduceIte, Finset.sum_range_succ',
          lane_shiftRight, Nat.add_zero, hd, Nat.shiftLeft_eq] at ih ⊢
        rw [h0p, h0m]; exact ⟨by linarith [ih.1], by linarith [ih.2]⟩
      · have hob : odd = false := Bool.eq_false_iff.mpr hodd
        subst hob
        have ih := mirrorKerAux_eq Ws Wc D false n (d + 1) (kp >>> Ws) (km >>> Ws)
          (ap + ((kp &&& laneMask Ws) <<< ((D + d) * Wc)) + ((kp &&& laneMask Ws) <<< ((D - d) * Wc)))
          (am + ((km &&& laneMask Ws) <<< ((D + d) * Wc)) + ((km &&& laneMask Ws) <<< ((D - d) * Wc)))
        have hidx : ∀ k : ℕ, d + 1 + k = d + (k + 1) := fun k => by omega
        simp_rw [hidx] at ih
        simp only [mirrorKerAux, hdb, Bool.false_eq_true, ↓reduceIte, Finset.sum_range_succ',
          lane_shiftRight, Nat.add_zero, hd, Nat.shiftLeft_eq] at ih ⊢
        rw [h0p, h0m]; exact ⟨by linarith [ih.1], by linarith [ih.2]⟩

lemma chirpKerAux_eq (Ws Wc shift lenOut : Nat) :
    ∀ (n d x acc : Nat),
      chirpKerAux Ws Wc (laneMask Ws) shift lenOut n d x acc =
        acc + ∑ k ∈ range n,
          ((if d + k < lenOut then lane Ws x k * 2 ^ ((shift + (d + k)) * Wc) else 0) +
           (if 0 < d + k ∧ d + k ≤ shift then lane Ws x k * 2 ^ ((shift - (d + k)) * Wc) else 0))
  | 0, _, _, acc => by simp [chirpKerAux]
  | n + 1, d, x, acc => by
    simp only [chirpKerAux]
    rw [chirpKerAux_eq Ws Wc shift lenOut n (d + 1) (x >>> Ws)]
    rw [Finset.sum_range_succ']
    have h0 : lane Ws x 0 = x &&& laneMask Ws := by simp [lane]
    simp_rw [lane_shiftRight, show ∀ k, d + 1 + k = d + (k + 1) from fun _ => by omega]
    simp only [Nat.add_zero, h0, Nat.shiftLeft_eq, Bool.and_eq_true, decide_eq_true_eq]
    split_ifs <;> ring


lemma laneInt_of_ball {P W Xp Xm j : ℕ} {x : ℝ} {b : Ival.Ball}
    (hb : Ival.Ball.mem P x b) (heq : laneInt W Xp Xm j = b.m) :
    |(laneInt W Xp Xm j : ℝ) / 2 ^ P - x| ≤ (b.r : ℝ) / 2 ^ P := by
  rw [heq, abs_sub_comm]; exact hb

lemma cnorm_le_re_im (z : ℂ) : ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z

theorem cexp_mod_period {sd Q M : ℕ} (hM : M = sd * Q) (hQ : (Q : ℂ) ≠ 0) (hsd : (sd : ℂ) ≠ 0)
    (m j : ℕ) :
    Complex.exp (2 * π * I * ((m : ℂ) / sd) * ((j : ℂ) / Q)) =
      Complex.exp (2 * π * I * (m : ℂ) * ((j % M : ℕ) : ℂ) / (M : ℂ)) := by
  have hM0 : (M : ℂ) ≠ 0 := by rw [hM]; push_cast; exact mul_ne_zero hsd hQ
  have hj : (j : ℂ) = ((j / M : ℕ) : ℂ) * (M : ℂ) + ((j % M : ℕ) : ℂ) := by
    have := (Nat.div_add_mod j M).symm
    have h2 : ((j : ℕ) : ℂ) = (((M * (j / M) + j % M : ℕ) : ℂ)) := by exact_mod_cast this
    push_cast at h2; linear_combination h2
  have hexp : 2 * π * I * ((m : ℂ) / sd) * ((j : ℂ) / Q) =
      2 * π * I * (m : ℂ) * ((j % M : ℕ) : ℂ) / (M : ℂ) + ((m * (j / M) : ℕ) : ℂ) * (2 * π * I) := by
    rw [hj, hM]; push_cast; field_simp; ring
  rw [hexp, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]


theorem SGroup.fourier_abs_le (G : SGroup) (y : ℝ) (ha : 0 < G.aR) :
    |G.fourier y| ≤ (∑ k ∈ range G.len, |G.cR k|) * (2 / Real.sqrt G.aR * Real.exp (-π * y ^ 2 / G.aR)) := by
  unfold fourier gbh
  calc |∑ k ∈ range G.len, G.cR k * (2 / Real.sqrt G.aR * Real.exp (-π * y ^ 2 / G.aR) * Real.cos (2 * π * G.sR k * y))|
      ≤ ∑ k ∈ range G.len, |G.cR k * (2 / Real.sqrt G.aR * Real.exp (-π * y ^ 2 / G.aR) * Real.cos (2 * π * G.sR k * y))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ range G.len, |G.cR k| * (2 / Real.sqrt G.aR * Real.exp (-π * y ^ 2 / G.aR)) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 / Real.sqrt G.aR * Real.exp (-π * y ^ 2 / G.aR))]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)) (abs_nonneg _)
    _ = _ := (Finset.sum_mul _ _ _).symm

theorem Rpair_mono_s {aT sT Y a s smax : ℝ} (ha : 0 ≤ a) (hs0 : 0 ≤ s) (hss : s ≤ smax) (hsY : smax ≤ Y) :
    Rpair aT sT Y a s ≤
      Real.exp (-π * a * (Y - smax) ^ 2 + π * aT * (Y - sT) ^ 2) +
      Real.exp (-π * a * Y ^ 2 + π * aT * (Y - sT) ^ 2) +
      2 / Real.sqrt a * Real.exp (-π * (1 / a) * Y ^ 2 + π * aT * (Y - sT) ^ 2) := by
  unfold Rpair
  have h1 : (Y - smax) ^ 2 ≤ (Y - s) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h2 : Y ^ 2 ≤ (Y + s) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hpa : 0 ≤ π * a := by positivity
  have e1 : Real.exp (-π * a * (Y - s) ^ 2 + π * aT * (Y - sT) ^ 2) ≤
      Real.exp (-π * a * (Y - smax) ^ 2 + π * aT * (Y - sT) ^ 2) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have e2 : Real.exp (-π * a * (Y + s) ^ 2 + π * aT * (Y - sT) ^ 2) ≤
      Real.exp (-π * a * Y ^ 2 + π * aT * (Y - sT) ^ 2) :=
    Real.exp_le_exp.mpr (by nlinarith)
  simp only [sub_zero]; linarith

end SignUnc.Swar
