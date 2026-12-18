module


public import SignUnc.SwarGroup

@[expose] public section

namespace SignUnc.Swar

open Finset BigOperators Real Complex SignUnc SignUnc.Chk Ival.Ball


noncomputable def gtc (a η : ℝ) (p : ℕ) (dx : ℝ) : ℝ :=
  Real.exp (-π * a * dx ^ 2) * ecoef (-2 * π * a * dx * η) (-π * a * η ^ 2) p

lemma gtc_neg (a η : ℝ) (p : ℕ) (dx : ℝ) : gtc a η p (-dx) = (-1 : ℝ) ^ p * gtc a η p dx := by
  unfold gtc
  have he : ecoef (-2 * π * a * (-dx) * η) (-π * a * η ^ 2) p = (-1 : ℝ) ^ p * ecoef (-2 * π * a * dx * η) (-π * a * η ^ 2) p := by
    have := ecoef_scale (-1 : ℝ) (-2 * π * a * dx * η) (-π * a * η ^ 2) p
    convert this using 2 <;> ring
  rw [neg_sq, he]; ring

lemma single_gauss_win_err {a η A B : ℝ} {Q D m : ℕ} {j s : ℤ} {u : ℝ}
    (ha : 0 ≤ a) (hQ : 0 < Q) (hη : 0 ≤ η) (hηQ : η ≤ (1 : ℝ) / Q) (hu : |u| ≤ 1)
    (hA : 2 * π * a * ((D : ℝ) / Q + η) * η ≤ A)
    (hB : π * a * η ^ 2 ≤ B) :
    |Real.exp (-π * a * ((j : ℝ) / Q + η * u - (s : ℝ) / Q) ^ 2) -
      if (j - s).natAbs ≤ D then ∑ p ∈ range (m + 1), gtc a η p (((j - s : ℤ) : ℝ) / Q) * u ^ p else 0| ≤
    ecoef A B (m + 1) + Real.exp (-π * a * (((D : ℝ) + 1) / Q - η) ^ 2) := by
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hA0 : 0 ≤ A := le_trans (by positivity) hA
  have hB0 : 0 ≤ B := le_trans (by positivity) hB
  by_cases hd : (j - s).natAbs ≤ D
  · simp only [hd, ↓reduceIte]
    have hgt := gauss_taylor_err (a := a) (s := (s : ℝ) / Q) (y0 := (j : ℝ) / Q) (η := η) (A := A) (B := B)
      (dmin := 0) ha hη le_rfl
      (fun x hx => by
        rw [Set.mem_Icc] at hx
        have hjs : |(j : ℝ) / Q - (s : ℝ) / Q| ≤ (D : ℝ) / Q := by
          rw [← sub_div, abs_div, abs_of_pos hQR]
          refine div_le_div_of_nonneg_right ?_ hQR.le
          have : (((j - s).natAbs : ℕ) : ℝ) ≤ (D : ℝ) := by exact_mod_cast hd
          rwa [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub] at this
        have hxs : |x - (s : ℝ) / Q| ≤ (D : ℝ) / Q + η := by
          rw [abs_le] at hjs ⊢; constructor <;> linarith
        rw [show 2 * π * a * (x - (s : ℝ) / Q) * η = (2 * π * a * η) * (x - (s : ℝ) / Q) by ring,
            abs_mul, abs_of_nonneg (by positivity)]
        exact (mul_le_mul_of_nonneg_left hxs (by positivity)).trans (by linarith))
      hB (fun _ _ => abs_nonneg _) m hu
    simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, Real.exp_zero, one_mul,
      show (j : ℝ) / Q - (s : ℝ) / Q = ((j - s : ℤ) : ℝ) / Q by push_cast; ring] at hgt
    have he_eq : ∀ p, Real.exp (-π * a * (((j - s : ℤ) : ℝ) / Q) ^ 2) *
        ecoef (-2 * π * a * (((j - s : ℤ) : ℝ) / Q) * η) (-π * a * η ^ 2) p =
        gtc a η p (((j - s : ℤ) : ℝ) / Q) := fun _ => rfl
    simp_rw [he_eq] at hgt
    linarith [Real.exp_pos (-π * a * (((D : ℝ) + 1) / Q - η) ^ 2)]
  · simp only [hd, ↓reduceIte, sub_zero, abs_of_pos (Real.exp_pos _)]
    have hge : D + 1 ≤ (j - s).natAbs := by omega
    have hjs : ((D : ℝ) + 1) / Q ≤ |(j : ℝ) / Q - (s : ℝ) / Q| := by
      rw [← sub_div, abs_div, abs_of_pos hQR]
      refine div_le_div_of_nonneg_right ?_ hQR.le
      have : (((D + 1 : ℕ) : ℝ)) ≤ (((j - s).natAbs : ℕ) : ℝ) := by exact_mod_cast hge
      rwa [Nat.cast_add, Nat.cast_one, Nat.cast_natAbs, Int.cast_abs, Int.cast_sub] at this
    have hgap : ((D : ℝ) + 1) / Q - η ≤ |(j : ℝ) / Q + η * u - (s : ℝ) / Q| := by
      rw [abs_le] at hu
      have h1 : |((j : ℝ) / Q - (s : ℝ) / Q)| - |η * u| ≤ |((j : ℝ) / Q - (s : ℝ) / Q) + η * u| := abs_sub_abs_le_abs_add _ _
      rw [abs_mul, abs_of_nonneg hη] at h1
      have : η * |u| ≤ η := mul_le_of_le_one_right hη (abs_le.mpr hu)
      rw [show (j : ℝ) / Q + η * u - (s : ℝ) / Q = ((j : ℝ) / Q - (s : ℝ) / Q) + η * u by ring]
      linarith
    have hgap0 : 0 ≤ ((D : ℝ) + 1) / Q - η := by
      have : (1 : ℝ) / Q ≤ ((D : ℝ) + 1) / Q := div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) D]) hQR.le
      linarith
    have hsq : (((D : ℝ) + 1) / Q - η) ^ 2 ≤ ((j : ℝ) / Q + η * u - (s : ℝ) / Q) ^ 2 := by
      rw [← sq_abs ((j : ℝ) / Q + η * u - (s : ℝ) / Q)]; exact pow_le_pow_left₀ hgap0 hgap 2
    have hexp : Real.exp (-π * a * ((j : ℝ) / Q + η * u - (s : ℝ) / Q) ^ 2) ≤
        Real.exp (-π * a * (((D : ℝ) + 1) / Q - η) ^ 2) := by
      apply Real.exp_le_exp.mpr
      have : 0 ≤ π * a := by positivity
      nlinarith
    linarith [ecoef_nonneg hA0 hB0 (m + 1)]


lemma mirrorKerFast_laneInt {D p kp km m : ℕ} (hD : D + 1 ≤ 2 ^ 20) (hm : m < 2 * D + 1) :
    (laneInt 160 (mirrorKerFast 80 160 D (p % 2 == 1) kp km).1
                 (mirrorKerFast 80 160 D (p % 2 == 1) kp km).2 m : ℝ) =
      (if m < D then (-1 : ℝ) ^ p * (laneInt 80 kp km (D - m) : ℝ)
       else (laneInt 80 kp km (m - D) : ℝ)) := by
  obtain ⟨_, _, hl⟩ := mirrorKerFast_spec (Ws := 80) (Wc := 160) (D := D) (odd := p % 2 == 1) (kp := kp) (km := km) (by omega) hD
  obtain ⟨h1, h2⟩ := hl m hm
  unfold laneInt; rw [h1, h2]
  by_cases hmd : m < D
  · simp only [hmd, ↓reduceIte]
    rcases Nat.even_or_odd p with ⟨r, hr⟩ | ⟨r, hr⟩
    · subst hr
      have hmod : (r + r) % 2 = 0 := by omega
      simp [hmod, show (-1 : ℝ) ^ (r + r) = 1 from Even.neg_one_pow ⟨r, rfl⟩]
    · subst hr
      have hmod : (2 * r + 1) % 2 = 1 := by omega
      simp only [hmod, beq_self_eq_true, ↓reduceIte, Int.cast_sub, Int.cast_natCast,
        show (-1 : ℝ) ^ (2 * r + 1) = -1 from Odd.neg_one_pow ⟨r, rfl⟩]
      ring
  · simp only [hmd, ↓reduceIte, Int.cast_sub, Int.cast_natCast]

private lemma mirrorKerFast_err {a η δφ : ℝ} {Q D p kp km : ℕ}
    (hD : D + 1 ≤ 2 ^ 20)
    (hphi : ∀ d ≤ D, |(laneInt 80 kp km d : ℝ) / 2 ^ 64 - gtc a η p ((d : ℝ) / Q)| ≤ δφ)
    {m : ℕ} (hm : m < 2 * D + 1) :
    |(laneInt 160 (mirrorKerFast 80 160 D (p % 2 == 1) kp km).1
                  (mirrorKerFast 80 160 D (p % 2 == 1) kp km).2 m : ℝ) / 2 ^ 64 -
      gtc a η p (((m - D : ℤ) : ℝ) / Q)| ≤ δφ := by
  rw [mirrorKerFast_laneInt hD hm]
  by_cases hmd : m < D
  · simp only [hmd, ↓reduceIte]
    have hneg : (((m : ℤ) - D : ℤ) : ℝ) / Q = -(((D - m : ℕ) : ℝ) / Q) := by
      rw [Nat.cast_sub hmd.le]; push_cast; ring
    rw [hneg, gtc_neg, mul_div_assoc, ← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact hphi (D - m) (by omega)
  · simp only [hmd, ↓reduceIte]
    have hpos : (((m : ℤ) - D : ℤ) : ℝ) / Q = ((m - D : ℕ) : ℝ) / Q := by
      rw [Nat.cast_sub (by omega)]; push_cast; rfl
    rw [hpos]; exact hphi (m - D) (by omega)

theorem spatial_conv_sym_sound {G : SGroup} {Q stride mOff mirCnt nSub D j0 lenOut B tol cs chunks p : ℕ}
    {η δφ L1 : ℝ} {kp km Bp Bm : ℕ}
    (hst : 0 < stride) (hB1 : 1 ≤ B) (hB : B ≤ 159)
    (hmir : mirCnt ≤ mOff / stride + 1) (hmn : mirCnt ≤ nSub) (hnsub : nSub ≤ G.len) (hn20 : nSub ≤ 2 ^ 20)
    (hD20 : D + 1 ≤ 2 ^ 20) (hfit : 2 * ((mOff + nSub * stride) * (2 ^ B * 2 ^ B)) < 2 ^ 160)
    (hcp_b : ∀ k < nSub, lane 80 G.cp k <<< 16 < 2 ^ (B - 1))
    (hcm_b : ∀ k < nSub, lane 80 G.cm k <<< 16 < 2 ^ (B - 1))
    (hkp_b : ∀ d < D + 1, lane 80 kp d < 2 ^ B)
    (hkm_b : ∀ d < D + 1, lane 80 km d < 2 ^ B)
    (hL1 : ∑ k ∈ range G.len, |G.cR k| ≤ L1) (hδφ : 0 ≤ δφ)
    (hphi : ∀ d ≤ D, |(laneInt 80 kp km d : ℝ) / 2 ^ 64 - gtc G.aR η p ((d : ℝ) / Q)| ≤ δφ)
    (hc_pos : ∀ k < G.len, ∀ t < lenOut, ((((j0 + t : ℕ) : ℤ) - ((k * stride : ℕ) : ℤ)).natAbs) ≤ D → k < nSub)
    (hc_neg : ∀ k < G.len, ∀ t < lenOut, j0 + t + k * stride ≤ D → k < mirCnt)
    (hchk :
      let ap := scatterSymFast 80 160 stride mOff 16 mirCnt nSub G.cp
      let am := scatterSymFast 80 160 stride mOff 16 mirCnt nSub G.cm
      let mk := mirrorKerFast 80 160 D (p % 2 == 1) kp km
      let sh := mOff + D + j0
      let zp := (ap * mk.1 + am * mk.2) >>> (sh * 160)
      let zm := (ap * mk.2 + am * mk.1) >>> (sh * 160)
      checkShiftChk cs 160 80 (laneMask 160) (laneMask 80) 64 tol chunks 0 lenOut zp zm Bp Bm = true) :
    ∀ t < lenOut,
      |(laneInt 80 Bp Bm t : ℝ) / 2 ^ 64 -
        ∑ k ∈ range G.len, G.cR k *
          ((if ((((j0 + t : ℕ) : ℤ) - ((k * stride : ℕ) : ℤ)).natAbs) ≤ D
            then gtc G.aR η p (((((j0 + t : ℕ) : ℤ) - ((k * stride : ℕ) : ℤ) : ℤ) : ℝ) / Q) else 0) +
           (if j0 + t + k * stride ≤ D
            then gtc G.aR η p (((j0 + t + k * stride : ℕ) : ℝ) / Q) else 0))| ≤
      2 * L1 * δφ + (tol : ℝ) / 2 ^ 128 := by
  dsimp only at hchk
  have hpowB : 2 * 2 ^ (B - 1) = 2 ^ B := by
    rw [← pow_succ', Nat.sub_add_cancel hB1]
  have hB160 : 2 ^ B < 2 ^ 160 := Nat.pow_lt_pow_right (by omega) (by omega)
  set ap := scatterSymFast 80 160 stride mOff 16 mirCnt nSub G.cp
  set am := scatterSymFast 80 160 stride mOff 16 mirCnt nSub G.cm
  set mk := mirrorKerFast 80 160 D (p % 2 == 1) kp km
  obtain ⟨hap_lt, hap_l⟩ := scatterSymFast_spec (Ws := 80) (Wc := 160) (cShift := 16) (x := G.cp) (by omega) hst (by omega) hmir hmn hn20
    (fun k hk => by have := hcp_b k hk; omega)
  obtain ⟨ham_lt, ham_l⟩ := scatterSymFast_spec (Ws := 80) (Wc := 160) (cShift := 16) (x := G.cm) (by omega) hst (by omega) hmir hmn hn20
    (fun k hk => by have := hcm_b k hk; omega)
  obtain ⟨hmk1_lt, hmk2_lt, hmk_l⟩ := mirrorKerFast_spec (Ws := 80) (Wc := 160) (D := D) (odd := p % 2 == 1) (kp := kp) (km := km) (by omega) hD20
  have hbap : ∀ m < mOff + nSub * stride, lane 160 ap m < 2 ^ B := by
    intro m hm; rw [hap_l m hm]
    split_ifs with h1 h2
    · have : (m - mOff) / stride < nSub := (Nat.div_lt_iff_lt_mul hst).mpr (by omega)
      have := hcp_b ((m - mOff) / stride) this; have := hcp_b ((mOff - m) / stride) (by omega); omega
    · have : (m - mOff) / stride < nSub := (Nat.div_lt_iff_lt_mul hst).mpr (by omega)
      have := hcp_b ((m - mOff) / stride) this; omega
    · have := hcp_b ((mOff - m) / stride) (by omega); omega
    · positivity
  have hbam : ∀ m < mOff + nSub * stride, lane 160 am m < 2 ^ B := by
    intro m hm; rw [ham_l m hm]
    split_ifs with h1 h2
    · have : (m - mOff) / stride < nSub := (Nat.div_lt_iff_lt_mul hst).mpr (by omega)
      have := hcm_b ((m - mOff) / stride) this; have := hcm_b ((mOff - m) / stride) (by omega); omega
    · have : (m - mOff) / stride < nSub := (Nat.div_lt_iff_lt_mul hst).mpr (by omega)
      have := hcm_b ((m - mOff) / stride) this; omega
    · have := hcm_b ((mOff - m) / stride) (by omega); omega
    · positivity
  have hcs := checkShiftChk_sound cs 160 80 64 tol chunks 0 lenOut _ _ Bp Bm hchk
  intro t ht
  have hconv := signed_mul_conv (Wc := 160) (B := B) (nA := mOff + nSub * stride) (nB := 2 * D + 1)
    (shift := mOff + D + j0) (by omega) hap_lt hbap ham_lt hbam
    hmk1_lt (fun m hm => by rw [(hmk_l m hm).1]; split_ifs <;> [exact hkm_b _ (by omega); exact hkp_b _ (by omega); exact hkp_b _ (by omega)])
    hmk2_lt (fun m hm => by rw [(hmk_l m hm).2]; split_ifs <;> [exact hkp_b _ (by omega); exact hkm_b _ (by omega); exact hkm_b _ (by omega)])
    hfit t
  let ker' : ℕ → ℝ := fun m => (laneInt 160 mk.1 mk.2 m : ℝ) / 2 ^ 64
  have hconv_eq : (laneInt 160 ((ap * mk.1 + am * mk.2) >>> ((mOff + D + j0) * 160))
                               ((ap * mk.2 + am * mk.1) >>> ((mOff + D + j0) * 160)) t : ℝ) / 2 ^ 128 =
      ∑ k ∈ range G.len, G.cR k *
        ((if ((((j0 + t : ℕ) : ℤ) - ((k * stride : ℕ) : ℤ)).natAbs) ≤ D
          then ker' (D + j0 + t - k * stride) else 0) +
         (if j0 + t + k * stride ≤ D
          then ker' (D + j0 + t + k * stride) else 0)) := by
    rw [hconv]; simp only [Int.cast_sum, Finset.sum_div]
    have hinner : ∀ u ∈ range (mOff + nSub * stride),
        (∑ m ∈ range (2 * D + 1),
          ((if u + m = mOff + D + j0 + t then laneInt 160 ap am u * laneInt 160 mk.1 mk.2 m else 0 : ℤ) : ℝ) / 2 ^ 128) =
        ((laneInt 160 ap am u : ℝ) / 2 ^ 64) *
          (if u ≤ mOff + D + j0 + t ∧ mOff + D + j0 + t - u < 2 * D + 1 then ker' (mOff + D + j0 + t - u) else 0) := by
      intro u _
      by_cases hu : u ≤ mOff + D + j0 + t ∧ mOff + D + j0 + t - u < 2 * D + 1
      · simp only [hu, and_self, ↓reduceIte]
        rw [Finset.sum_eq_single (mOff + D + j0 + t - u)]
        · simp only [show u + (mOff + D + j0 + t - u) = mOff + D + j0 + t by omega, ↓reduceIte, Int.cast_mul, ker']; ring
        · intro m _ hne; simp [show ¬ u + m = mOff + D + j0 + t by omega]
        · intro hc; exact absurd (Finset.mem_range.mpr hu.2) hc
      · simp only [hu, ↓reduceIte, mul_zero]
        refine Finset.sum_eq_zero fun m hm => ?_
        have := Finset.mem_range.mp hm; simp [show ¬ u + m = mOff + D + j0 + t by omega]
    refine (Finset.sum_congr rfl hinner).trans ?_
    let Wf : ℕ → ℝ := fun u =>
      if u ≤ mOff + D + j0 + t ∧ mOff + D + j0 + t - u < 2 * D + 1 then ker' (mOff + D + j0 + t - u) else 0
    have hsplit : ∀ u ∈ range (mOff + nSub * stride),
        ((laneInt 160 ap am u : ℝ) / 2 ^ 64) * Wf u =
        (if mOff ≤ u ∧ (u - mOff) % stride = 0 then G.cR ((u - mOff) / stride) * Wf u else 0) +
        (if 0 < mirCnt ∧ u ≤ mOff ∧ (mOff - u) % stride = 0 ∧ (mOff - u) / stride < mirCnt
          then G.cR ((mOff - u) / stride) * Wf u else 0) := by
      intro u hu
      have hu' : u < mOff + nSub * stride := Finset.mem_range.mp hu
      unfold SGroup.cR laneInt; rw [hap_l u hu', ham_l u hu']
      simp only [Nat.shiftLeft_eq]
      split_ifs <;> push_cast <;> ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have hms_le : 0 < mirCnt → (mirCnt - 1) * stride ≤ mOff := fun hmc =>
      (Nat.mul_le_mul_right stride (show mirCnt - 1 ≤ mOff / stride by omega)).trans (Nat.div_mul_le_self mOff stride)
    have hsum1 : ∑ u ∈ range (mOff + nSub * stride),
          (if mOff ≤ u ∧ (u - mOff) % stride = 0 then G.cR ((u - mOff) / stride) * Wf u else 0) =
        ∑ k ∈ range nSub, G.cR k * Wf (mOff + k * stride) := by
      rw [← Finset.sum_filter]
      symm
      refine Finset.sum_nbij' (fun k => mOff + k * stride) (fun u => (u - mOff) / stride) ?_ ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
        refine ⟨by have := Nat.mul_lt_mul_of_pos_right hk hst; omega, by omega, by simp⟩
      · intro u hu; simp only [Finset.mem_filter, Finset.mem_range] at hu ⊢
        exact (Nat.div_lt_iff_lt_mul hst).mpr (by omega)
      · intro k _; simp [Nat.mul_div_cancel _ hst]
      · intro u hu; simp only [Finset.mem_filter] at hu
        have := Nat.div_add_mod (u - mOff) stride; rw [Nat.mul_comm, hu.2.2, add_zero] at this; omega
      · intro k _; simp [Nat.mul_div_cancel _ hst]
    have hsum2 : ∑ u ∈ range (mOff + nSub * stride),
          (if 0 < mirCnt ∧ u ≤ mOff ∧ (mOff - u) % stride = 0 ∧ (mOff - u) / stride < mirCnt
            then G.cR ((mOff - u) / stride) * Wf u else 0) =
        ∑ k ∈ range mirCnt, G.cR k * Wf (mOff - k * stride) := by
      by_cases hmc : mirCnt = 0
      · subst hmc; simp
      · have hmc_pos : 0 < mirCnt := by omega
        have hms := hms_le hmc_pos
        rw [← Finset.sum_filter]; symm
        refine Finset.sum_nbij' (fun k => mOff - k * stride) (fun u => (mOff - u) / stride) ?_ ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
          have hks : k * stride ≤ mOff := (Nat.mul_le_mul_right stride (by omega : k ≤ mirCnt - 1)).trans hms
          have hns : 0 < nSub * stride := Nat.mul_pos (by omega) hst
          refine ⟨by omega, hmc_pos, by omega, by rw [Nat.sub_sub_self hks]; exact Nat.mul_mod_left k stride,
            by rw [Nat.sub_sub_self hks, Nat.mul_div_cancel _ hst]; exact hk⟩
        · intro u hu; simp only [Finset.mem_filter, Finset.mem_range] at hu ⊢; exact hu.2.2.2.2
        · intro k hk; simp only [Finset.mem_range] at hk
          have hks : k * stride ≤ mOff := (Nat.mul_le_mul_right stride (by omega : k ≤ mirCnt - 1)).trans hms
          simp [Nat.sub_sub_self hks, Nat.mul_div_cancel _ hst]
        · intro u hu; simp only [Finset.mem_filter] at hu
          have := Nat.div_add_mod (mOff - u) stride; rw [Nat.mul_comm, hu.2.2.2.1, add_zero] at this; omega
        · intro k hk; simp only [Finset.mem_range] at hk
          have hks : k * stride ≤ mOff := (Nat.mul_le_mul_right stride (by omega : k ≤ mirCnt - 1)).trans hms
          simp [Nat.sub_sub_self hks, Nat.mul_div_cancel _ hst]
    rw [hsum1, hsum2]
    have hex1 : ∑ k ∈ range nSub, G.cR k * Wf (mOff + k * stride) =
        ∑ k ∈ range G.len, G.cR k * (if ((((j0 + t : ℕ) : ℤ) - ((k * stride : ℕ) : ℤ)).natAbs) ≤ D
          then ker' (D + j0 + t - k * stride) else 0) := by
      have heq_sub : ∑ k ∈ range nSub, G.cR k * Wf (mOff + k * stride) =
          ∑ k ∈ range nSub, G.cR k * (if ((((j0 + t : ℕ) : ℤ) - ((k * stride : ℕ) : ℤ)).natAbs) ≤ D
            then ker' (D + j0 + t - k * stride) else 0) := by
        refine Finset.sum_congr rfl fun k _ => ?_; dsimp only [Wf]
        congr 1; by_cases h1 : ((((j0 + t : ℕ) : ℤ) - ((k * stride : ℕ) : ℤ)).natAbs) ≤ D
        · simp only [show mOff + k * stride ≤ mOff + D + j0 + t by omega,
                     show mOff + D + j0 + t - (mOff + k * stride) = D + j0 + t - k * stride by omega,
                     show D + j0 + t - k * stride < 2 * D + 1 by omega, and_self, h1, ↓reduceIte]
        · simp only [show ¬ (mOff + k * stride ≤ mOff + D + j0 + t ∧ mOff + D + j0 + t - (mOff + k * stride) < 2 * D + 1) by omega, h1, ↓reduceIte]
      rw [heq_sub]
      refine Finset.sum_subset (Finset.range_mono hnsub) fun k hk hkn => ?_
      have hk' : k < G.len := Finset.mem_range.mp hk
      have hkn' : ¬ k < nSub := by simpa using hkn
      have hnot : ¬ ((((j0 + t : ℕ) : ℤ) - ((k * stride : ℕ) : ℤ)).natAbs) ≤ D := fun h => hkn' (hc_pos k hk' t ht h)
      simp only [hnot, ↓reduceIte, mul_zero]
    have hex2 : ∑ k ∈ range mirCnt, G.cR k * Wf (mOff - k * stride) =
        ∑ k ∈ range G.len, G.cR k * (if j0 + t + k * stride ≤ D
          then ker' (D + j0 + t + k * stride) else 0) := by
      have heq_sub : ∑ k ∈ range mirCnt, G.cR k * Wf (mOff - k * stride) =
          ∑ k ∈ range mirCnt, G.cR k * (if j0 + t + k * stride ≤ D
            then ker' (D + j0 + t + k * stride) else 0) := by
        refine Finset.sum_congr rfl fun k hk => ?_; dsimp only [Wf]
        have hk' : k < mirCnt := Finset.mem_range.mp hk
        have hks : k * stride ≤ mOff := (Nat.mul_le_mul_right stride (by omega : k ≤ mirCnt - 1)).trans (hms_le (by omega))
        congr 1; by_cases h1 : j0 + t + k * stride ≤ D
        · simp only [show mOff - k * stride ≤ mOff + D + j0 + t by omega,
                     show mOff + D + j0 + t - (mOff - k * stride) = D + j0 + t + k * stride by omega,
                     show D + j0 + t + k * stride < 2 * D + 1 by omega, and_self, h1, ↓reduceIte]
        · simp only [show ¬ (mOff - k * stride ≤ mOff + D + j0 + t ∧ mOff + D + j0 + t - (mOff - k * stride) < 2 * D + 1) by omega, h1, ↓reduceIte]
      rw [heq_sub]
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hkn => ?_
      have hk' : k < G.len := Finset.mem_range.mp hk
      have hkn' : ¬ k < mirCnt := by simpa using hkn
      simp only [show ¬ j0 + t + k * stride ≤ D from fun h => hkn' (hc_neg k hk' t ht h), ↓reduceIte, mul_zero]
    rw [hex1, hex2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hrnd : |(laneInt 80 Bp Bm t : ℝ) / 2 ^ 64 -
      (laneInt 160 ((ap * mk.1 + am * mk.2) >>> ((mOff + D + j0) * 160))
                   ((ap * mk.2 + am * mk.1) >>> ((mOff + D + j0) * 160)) t : ℝ) / 2 ^ 128| ≤ (tol : ℝ) / 2 ^ 128 := by
    have hr := hcs t (by omega) (by omega)
    have hRR := abs_int_cast_le hr
    push_cast at hRR
    rw [show (18446744073709551616 : ℝ) = 2 ^ 64 by norm_num] at hRR
    rw [show (laneInt 80 Bp Bm t : ℝ) / 2 ^ 64 - _ / 2 ^ 128 =
        -((laneInt 160 _ _ t : ℝ) - (laneInt 80 Bp Bm t : ℝ) * 2 ^ 64) / 2 ^ 128 by ring,
        abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 128)]
    exact div_le_div_of_nonneg_right hRR (by positivity)
  have hker_diff : |(laneInt 160 ((ap * mk.1 + am * mk.2) >>> ((mOff + D + j0) * 160))
                                 ((ap * mk.2 + am * mk.1) >>> ((mOff + D + j0) * 160)) t : ℝ) / 2 ^ 128 -
      ∑ k ∈ range G.len, G.cR k *
        ((if ((((j0 + t : ℕ) : ℤ) - ((k * stride : ℕ) : ℤ)).natAbs) ≤ D
          then gtc G.aR η p (((((j0 + t : ℕ) : ℤ) - ((k * stride : ℕ) : ℤ) : ℤ) : ℝ) / Q) else 0) +
         (if j0 + t + k * stride ≤ D
          then gtc G.aR η p (((j0 + t + k * stride : ℕ) : ℝ) / Q) else 0))| ≤ 2 * L1 * δφ := by
    rw [hconv_eq, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ k ∈ range G.len, |G.cR k| * (2 * δφ) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [← mul_sub, abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have e1 : |(if ((((j0 + t : ℕ) : ℤ) - ((k * stride : ℕ) : ℤ)).natAbs) ≤ D then ker' (D + j0 + t - k * stride) else 0) -
              (if ((((j0 + t : ℕ) : ℤ) - ((k * stride : ℕ) : ℤ)).natAbs) ≤ D
                then gtc G.aR η p (((((j0 + t : ℕ) : ℤ) - ((k * stride : ℕ) : ℤ) : ℤ) : ℝ) / Q) else 0)| ≤ δφ := by
            by_cases h1 : ((((j0 + t : ℕ) : ℤ) - ((k * stride : ℕ) : ℤ)).natAbs) ≤ D
            · simp only [h1, ↓reduceIte]
              have hm := mirrorKerFast_err hD20 hphi (m := D + j0 + t - k * stride) (by omega)
              rwa [show ((D + j0 + t - k * stride : ℕ) : ℤ) - D = ((j0 + t : ℕ) : ℤ) - ((k * stride : ℕ) : ℤ) by omega] at hm
            · simp only [h1, ↓reduceIte, sub_self, abs_zero, hδφ]
          have e2 : |(if j0 + t + k * stride ≤ D then ker' (D + j0 + t + k * stride) else 0) -
              (if j0 + t + k * stride ≤ D then gtc G.aR η p (((j0 + t + k * stride : ℕ) : ℝ) / Q) else 0)| ≤ δφ := by
            by_cases h1 : j0 + t + k * stride ≤ D
            · simp only [h1, ↓reduceIte]
              have hm := mirrorKerFast_err hD20 hphi (m := D + j0 + t + k * stride) (by omega)
              rwa [show ((D + j0 + t + k * stride : ℕ) : ℤ) - D = ((j0 + t + k * stride : ℕ) : ℤ) by omega, Int.cast_natCast] at hm
            · simp only [h1, ↓reduceIte, sub_self, abs_zero, hδφ]
          rw [show ((if ((((j0 + t : ℕ) : ℤ) - ((k * stride : ℕ) : ℤ)).natAbs) ≤ D then ker' (D + j0 + t - k * stride) else 0) +
                (if j0 + t + k * stride ≤ D then ker' (D + j0 + t + k * stride) else 0)) -
                ((if ((((j0 + t : ℕ) : ℤ) - ((k * stride : ℕ) : ℤ)).natAbs) ≤ D
                  then gtc G.aR η p (((((j0 + t : ℕ) : ℤ) - ((k * stride : ℕ) : ℤ) : ℤ) : ℝ) / Q) else 0) +
                 (if j0 + t + k * stride ≤ D
                  then gtc G.aR η p (((j0 + t + k * stride : ℕ) : ℝ) / Q) else 0)) =
              ((if ((((j0 + t : ℕ) : ℤ) - ((k * stride : ℕ) : ℤ)).natAbs) ≤ D then ker' (D + j0 + t - k * stride) else 0) -
                (if ((((j0 + t : ℕ) : ℤ) - ((k * stride : ℕ) : ℤ)).natAbs) ≤ D
                  then gtc G.aR η p (((((j0 + t : ℕ) : ℤ) - ((k * stride : ℕ) : ℤ) : ℤ) : ℝ) / Q) else 0)) +
              ((if j0 + t + k * stride ≤ D then ker' (D + j0 + t + k * stride) else 0) -
                (if j0 + t + k * stride ≤ D
                  then gtc G.aR η p (((j0 + t + k * stride : ℕ) : ℝ) / Q) else 0)) by ring]
          exact (abs_add_le _ _).trans ((add_le_add e1 e2).trans_eq (by ring))
      _ = (∑ k ∈ range G.len, |G.cR k|) * (2 * δφ) := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := by nlinarith
  linarith [abs_sub_le ((laneInt 80 Bp Bm t : ℝ) / 2 ^ 64)
    ((laneInt 160 ((ap * mk.1 + am * mk.2) >>> ((mOff + D + j0) * 160))
                  ((ap * mk.2 + am * mk.1) >>> ((mOff + D + j0) * 160)) t : ℝ) / 2 ^ 128)
    (∑ k ∈ range G.len, G.cR k *
      ((if ((((j0 + t : ℕ) : ℤ) - ((k * stride : ℕ) : ℤ)).natAbs) ≤ D
        then gtc G.aR η p (((((j0 + t : ℕ) : ℤ) - ((k * stride : ℕ) : ℤ) : ℤ) : ℝ) / Q) else 0) +
       (if j0 + t + k * stride ≤ D
        then gtc G.aR η p (((j0 + t + k * stride : ℕ) : ℝ) / Q) else 0)))]

theorem spatial_conv_nomir_sound {G : SGroup} {Q stride kStart nSub D j0 lenOut B tol cs chunks p : ℕ}
    {η δφ L1 : ℝ} {kp km Bp Bm : ℕ}
    (hst : 0 < stride) (_hB : B ≤ 159) (hks : kStart * stride ≤ j0) (hks_end : kStart + nSub ≤ G.len)
    (hn20 : nSub ≤ 2 ^ 20) (hD20 : D + 1 ≤ 2 ^ 20) (hj0D : D + 1 ≤ j0)
    (hfit : 2 * ((nSub * stride) * (2 ^ B * 2 ^ B)) < 2 ^ 160)
    (hcp_b : ∀ k < nSub, lane 80 G.cp (kStart + k) <<< 16 < 2 ^ B)
    (hcm_b : ∀ k < nSub, lane 80 G.cm (kStart + k) <<< 16 < 2 ^ B)
    (hkp_b : ∀ d < D + 1, lane 80 kp d < 2 ^ B)
    (hkm_b : ∀ d < D + 1, lane 80 km d < 2 ^ B)
    (hL1 : ∑ k ∈ range G.len, |G.cR k| ≤ L1) (hδφ : 0 ≤ δφ)
    (hphi : ∀ d ≤ D, |(laneInt 80 kp km d : ℝ) / 2 ^ 64 - gtc G.aR η p ((d : ℝ) / Q)| ≤ δφ)
    (hc_lo : ∀ k < kStart, k * stride + D < j0)
    (hc_hi : ∀ k, kStart + nSub ≤ k → k < G.len → j0 + lenOut - 1 + D < k * stride)
    (hchk :
      let ap := scatterTree 80 160 stride 16 nSub (G.cp >>> (kStart * 80))
      let am := scatterTree 80 160 stride 16 nSub (G.cm >>> (kStart * 80))
      let mk := mirrorKerFast 80 160 D (p % 2 == 1) kp km
      let sh := D + j0 - kStart * stride
      let zp := (ap * mk.1 + am * mk.2) >>> (sh * 160)
      let zm := (ap * mk.2 + am * mk.1) >>> (sh * 160)
      checkShiftChk cs 160 80 (laneMask 160) (laneMask 80) 64 tol chunks 0 lenOut zp zm Bp Bm = true) :
    ∀ t < lenOut,
      |(laneInt 80 Bp Bm t : ℝ) / 2 ^ 64 -
        ∑ k ∈ range G.len, G.cR k *
          ((if ((((j0 + t : ℕ) : ℤ) - ((k * stride : ℕ) : ℤ)).natAbs) ≤ D
            then gtc G.aR η p (((((j0 + t : ℕ) : ℤ) - ((k * stride : ℕ) : ℤ) : ℤ) : ℝ) / Q) else 0) +
           (if j0 + t + k * stride ≤ D
            then gtc G.aR η p (((j0 + t + k * stride : ℕ) : ℝ) / Q) else 0))| ≤
      L1 * δφ + (tol : ℝ) / 2 ^ 128 := by
  dsimp only at hchk
  set ap := scatterTree 80 160 stride 16 nSub (G.cp >>> (kStart * 80))
  set am := scatterTree 80 160 stride 16 nSub (G.cm >>> (kStart * 80))
  set mk := mirrorKerFast 80 160 D (p % 2 == 1) kp km
  set sh := D + j0 - kStart * stride
  obtain ⟨hap_lt, hap_l⟩ := scatterTreeAux_spec 80 160 stride 16 hst (by omega) 20 nSub (G.cp >>> (kStart * 80)) hn20
  obtain ⟨ham_lt, ham_l⟩ := scatterTreeAux_spec 80 160 stride 16 hst (by omega) 20 nSub (G.cm >>> (kStart * 80)) hn20
  change ap < _ at hap_lt; change ∀ m < nSub * stride, lane 160 ap m = _ at hap_l
  change am < _ at ham_lt; change ∀ m < nSub * stride, lane 160 am m = _ at ham_l
  obtain ⟨hmk1_lt, hmk2_lt, hmk_l⟩ := mirrorKerFast_spec (Ws := 80) (Wc := 160) (D := D) (odd := p % 2 == 1) (kp := kp) (km := km) (by omega) hD20
  have hbap : ∀ m < nSub * stride, lane 160 ap m < 2 ^ B := by
    intro m hm; rw [hap_l m hm]; split_ifs
    · rw [lane_shiftRight_mul]; exact hcp_b _ ((Nat.div_lt_iff_lt_mul hst).mpr hm)
    · positivity
  have hbam : ∀ m < nSub * stride, lane 160 am m < 2 ^ B := by
    intro m hm; rw [ham_l m hm]; split_ifs
    · rw [lane_shiftRight_mul]; exact hcm_b _ ((Nat.div_lt_iff_lt_mul hst).mpr hm)
    · positivity
  have hcs := checkShiftChk_sound cs 160 80 64 tol chunks 0 lenOut _ _ Bp Bm hchk
  intro t ht
  have hconv := signed_mul_conv (Wc := 160) (B := B) (nA := nSub * stride) (nB := 2 * D + 1)
    (shift := sh) (by omega) hap_lt hbap ham_lt hbam
    hmk1_lt (fun m hm => by rw [(hmk_l m hm).1]; split_ifs <;> [exact hkm_b _ (by omega); exact hkp_b _ (by omega); exact hkp_b _ (by omega)])
    hmk2_lt (fun m hm => by rw [(hmk_l m hm).2]; split_ifs <;> [exact hkp_b _ (by omega); exact hkm_b _ (by omega); exact hkm_b _ (by omega)])
    hfit t
  let ker' : ℕ → ℝ := fun m => (laneInt 160 mk.1 mk.2 m : ℝ) / 2 ^ 64
  let Wf : ℕ → ℝ := fun u => if u ≤ sh + t ∧ sh + t - u < 2 * D + 1 then ker' (sh + t - u) else 0
  have hconv_eq : (laneInt 160 ((ap * mk.1 + am * mk.2) >>> (sh * 160))
                               ((ap * mk.2 + am * mk.1) >>> (sh * 160)) t : ℝ) / 2 ^ 128 =
      ∑ k ∈ range G.len, G.cR k *
        (if ((((j0 + t : ℕ) : ℤ) - ((k * stride : ℕ) : ℤ)).natAbs) ≤ D
          then ker' (D + j0 + t - k * stride) else 0) := by
    rw [hconv]; simp only [Int.cast_sum, Finset.sum_div]
    have hinner : ∀ u ∈ range (nSub * stride),
        (∑ m ∈ range (2 * D + 1),
          ((if u + m = sh + t then laneInt 160 ap am u * laneInt 160 mk.1 mk.2 m else 0 : ℤ) : ℝ) / 2 ^ 128) =
        (if u % stride = 0 then G.cR (kStart + u / stride) * Wf u else 0) := by
      intro u hu
      have hu' : u < nSub * stride := Finset.mem_range.mp hu
      have hs1 : (∑ m ∈ range (2 * D + 1),
          ((if u + m = sh + t then laneInt 160 ap am u * laneInt 160 mk.1 mk.2 m else 0 : ℤ) : ℝ) / 2 ^ 128) =
          ((laneInt 160 ap am u : ℝ) / 2 ^ 64) * Wf u := by
        dsimp only [Wf]; by_cases h1 : u ≤ sh + t ∧ sh + t - u < 2 * D + 1
        · simp only [h1, and_self, ↓reduceIte]; rw [Finset.sum_eq_single (sh + t - u)]
          · simp only [show u + (sh + t - u) = sh + t by omega, ↓reduceIte, Int.cast_mul, ker']; ring
          · intro m _ hne; simp [show ¬ u + m = sh + t by omega]
          · intro hc; exact absurd (Finset.mem_range.mpr h1.2) hc
        · simp only [h1, ↓reduceIte, mul_zero]; refine Finset.sum_eq_zero fun m hm => ?_
          have := Finset.mem_range.mp hm; simp [show ¬ u + m = sh + t by omega]
      rw [hs1]; unfold SGroup.cR laneInt; rw [hap_l u hu', ham_l u hu']
      simp only [Nat.shiftLeft_eq]
      split_ifs
      · simp only [lane_shiftRight_mul]; push_cast; ring
      · simp
    refine (Finset.sum_congr rfl hinner).trans ?_
    rw [← Finset.sum_filter]
    symm
    have hsub : ∑ k ∈ range G.len, G.cR k * (if ((((j0 + t : ℕ) : ℤ) - ((k * stride : ℕ) : ℤ)).natAbs) ≤ D
          then ker' (D + j0 + t - k * stride) else 0) =
        ∑ r ∈ range nSub, G.cR (kStart + r) * Wf (r * stride) := by
      have hf : ∑ k ∈ range G.len, G.cR k * (if ((((j0 + t : ℕ) : ℤ) - ((k * stride : ℕ) : ℤ)).natAbs) ≤ D
            then ker' (D + j0 + t - k * stride) else 0) =
          ∑ k ∈ (range G.len).filter (fun k => kStart ≤ k ∧ k < kStart + nSub),
            G.cR k * (if ((((j0 + t : ℕ) : ℤ) - ((k * stride : ℕ) : ℤ)).natAbs) ≤ D
              then ker' (D + j0 + t - k * stride) else 0) := by
        symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk hkf => ?_
        have hk' : k < G.len := Finset.mem_range.mp hk
        have hnot : ¬ (kStart ≤ k ∧ k < kStart + nSub) := fun h => hkf (Finset.mem_filter.mpr ⟨hk, h⟩)
        have hout : ¬ ((((j0 + t : ℕ) : ℤ) - ((k * stride : ℕ) : ℤ)).natAbs) ≤ D := by
          rcases lt_or_ge k kStart with hlt | hge
          · have := hc_lo k hlt; omega
          · have := hc_hi k (by omega) hk'; omega
        simp only [hout, ↓reduceIte, mul_zero]
      rw [hf]
      refine Finset.sum_nbij' (fun k => k - kStart) (fun r => kStart + r) ?_ ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega
      · intro r hr; simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢; omega
      · intro k hk; simp only [Finset.mem_filter] at hk; omega
      · intro r _; omega
      · intro k hk; simp only [Finset.mem_filter] at hk
        rw [show kStart + (k - kStart) = k by omega]; congr 1; dsimp only [Wf, sh]
        have hmul : (k - kStart) * stride + kStart * stride = k * stride := by rw [← Nat.add_mul, Nat.sub_add_cancel hk.2.1]
        by_cases h1 : ((((j0 + t : ℕ) : ℤ) - ((k * stride : ℕ) : ℤ)).natAbs) ≤ D
        · simp only [h1, show (k - kStart) * stride ≤ D + j0 - kStart * stride + t by omega,
                     show D + j0 - kStart * stride + t - (k - kStart) * stride = D + j0 + t - k * stride by omega,
                     show D + j0 + t - k * stride < 2 * D + 1 by omega, and_self, ↓reduceIte]
        · simp only [h1, show ¬ ((k - kStart) * stride ≤ D + j0 - kStart * stride + t ∧
                     D + j0 - kStart * stride + t - (k - kStart) * stride < 2 * D + 1) by omega, ↓reduceIte]
    rw [hsub]
    refine Finset.sum_nbij' (fun r => r * stride) (fun u => u / stride) ?_ ?_ ?_ ?_ ?_
    · intro r hr; simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢
      exact ⟨Nat.mul_lt_mul_of_pos_right hr hst, Nat.mul_mod_left r stride⟩
    · intro u hu; simp only [Finset.mem_filter, Finset.mem_range] at hu ⊢
      exact (Nat.div_lt_iff_lt_mul hst).mpr hu.1
    · intro r _; exact Nat.mul_div_cancel r hst
    · intro u hu; simp only [Finset.mem_filter] at hu
      have := Nat.div_add_mod u stride; rw [hu.2, add_zero] at this; linarith
    · intro r _; rw [Nat.mul_div_cancel r hst]
  have hzero_neg : ∀ k : ℕ, (if j0 + t + k * stride ≤ D then gtc G.aR η p (((j0 + t + k * stride : ℕ) : ℝ) / Q) else 0) = 0 :=
    fun k => by simp [show ¬ j0 + t + k * stride ≤ D by omega]
  simp_rw [hzero_neg, add_zero]
  have hrnd : |(laneInt 80 Bp Bm t : ℝ) / 2 ^ 64 -
      (laneInt 160 ((ap * mk.1 + am * mk.2) >>> (sh * 160))
                   ((ap * mk.2 + am * mk.1) >>> (sh * 160)) t : ℝ) / 2 ^ 128| ≤ (tol : ℝ) / 2 ^ 128 := by
    have hr := hcs t (by omega) (by omega)
    have hRR := abs_int_cast_le hr
    push_cast at hRR
    rw [show (18446744073709551616 : ℝ) = 2 ^ 64 by norm_num] at hRR
    rw [show (laneInt 80 Bp Bm t : ℝ) / 2 ^ 64 - _ / 2 ^ 128 =
        -((laneInt 160 _ _ t : ℝ) - (laneInt 80 Bp Bm t : ℝ) * 2 ^ 64) / 2 ^ 128 by ring,
        abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 128)]
    exact div_le_div_of_nonneg_right hRR (by positivity)
  have hker_diff : |(laneInt 160 ((ap * mk.1 + am * mk.2) >>> (sh * 160))
                                 ((ap * mk.2 + am * mk.1) >>> (sh * 160)) t : ℝ) / 2 ^ 128 -
      ∑ k ∈ range G.len, G.cR k *
        (if ((((j0 + t : ℕ) : ℤ) - ((k * stride : ℕ) : ℤ)).natAbs) ≤ D
          then gtc G.aR η p (((((j0 + t : ℕ) : ℤ) - ((k * stride : ℕ) : ℤ) : ℤ) : ℝ) / Q) else 0)| ≤ L1 * δφ := by
    rw [hconv_eq, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ k ∈ range G.len, |G.cR k| * δφ := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [← mul_sub, abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          by_cases h1 : ((((j0 + t : ℕ) : ℤ) - ((k * stride : ℕ) : ℤ)).natAbs) ≤ D
          · simp only [h1, ↓reduceIte]
            have hm := mirrorKerFast_err hD20 hphi (m := D + j0 + t - k * stride) (by omega)
            rwa [show ((D + j0 + t - k * stride : ℕ) : ℤ) - D = ((j0 + t : ℕ) : ℤ) - ((k * stride : ℕ) : ℤ) by omega] at hm
          · simp only [h1, ↓reduceIte, sub_self, abs_zero, hδφ]
      _ = (∑ k ∈ range G.len, |G.cR k|) * δφ := (Finset.sum_mul _ _ _).symm
      _ ≤ L1 * δφ := mul_le_mul_of_nonneg_right hL1 hδφ
  linarith [abs_sub_le ((laneInt 80 Bp Bm t : ℝ) / 2 ^ 64)
    ((laneInt 160 ((ap * mk.1 + am * mk.2) >>> (sh * 160))
                  ((ap * mk.2 + am * mk.1) >>> (sh * 160)) t : ℝ) / 2 ^ 128)
    (∑ k ∈ range G.len, G.cR k *
      (if ((((j0 + t : ℕ) : ℤ) - ((k * stride : ℕ) : ℤ)).natAbs) ≤ D
        then gtc G.aR η p (((((j0 + t : ℕ) : ℤ) - ((k * stride : ℕ) : ℤ) : ℤ) : ℝ) / Q) else 0))]


theorem group_spatial_taylor {G : SGroup} {Q stride D m : ℕ} {η A B L1 : ℝ}
    {Bp Bm : ℕ → ℕ} {δB : ℕ → ℝ}
    (hk0 : G.k0 = 0) (hst : 0 < stride) (hQ : 0 < Q) (hQs : stride * G.sd = Q)
    (hη : 0 ≤ η) (hηQ : η ≤ (1 : ℝ) / Q)
    (hA : 2 * π * G.aR * ((D : ℝ) / Q + η) * η ≤ A)
    (hB : π * G.aR * η ^ 2 ≤ B)
    (hL1 : ∑ k ∈ range G.len, |G.cR k| ≤ L1)
    {j t : ℕ}
    (hBp : ∀ p ≤ m,
      |(laneInt 80 (Bp p) (Bm p) t : ℝ) / 2 ^ 64 -
        ∑ k ∈ range G.len, G.cR k *
          ((if ((((j : ℕ) : ℤ) - ((k * stride : ℕ) : ℤ)).natAbs) ≤ D
            then gtc G.aR η p (((((j : ℕ) : ℤ) - ((k * stride : ℕ) : ℤ) : ℤ) : ℝ) / Q) else 0) +
           (if j + k * stride ≤ D
            then gtc G.aR η p (((j + k * stride : ℕ) : ℝ) / Q) else 0))| ≤ δB p)
    {u : ℝ} (hu : |u| ≤ 1) :
    |G.spatial ((j : ℝ) / Q + η * u) -
      ∑ p ∈ range (m + 1), (laneInt 80 (Bp p) (Bm p) t : ℝ) / 2 ^ 64 * u ^ p| ≤
    (∑ p ∈ range (m + 1), δB p) +
      2 * L1 * (ecoef A B (m + 1) + Real.exp (-π * G.aR * (((D : ℝ) + 1) / Q - η) ^ 2)) := by
  have ha0 : 0 ≤ G.aR := by unfold SGroup.aR; positivity
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hsdR : (0 : ℝ) < G.sd := by
    have : 0 < G.sd := by nlinarith
    exact_mod_cast this
  have hs_eq : ∀ k : ℕ, G.sR k = ((k * stride : ℕ) : ℝ) / Q := by
    intro k; simp only [SGroup.sR, hk0, Nat.zero_add, ← hQs, Nat.cast_mul]; field_simp
  let exB : ℕ → ℝ := fun p =>
    ∑ k ∈ range G.len, G.cR k *
      ((if (((j : ℤ) - (k * stride : ℕ)).natAbs) ≤ D
        then gtc G.aR η p (((((j : ℤ) - (k * stride : ℕ)) : ℤ) : ℝ) / Q) else 0) +
       (if j + k * stride ≤ D
        then gtc G.aR η p (((j + k * stride : ℕ) : ℝ) / Q) else 0))
  have hex_swap : ∑ p ∈ range (m + 1), exB p * u ^ p =
      ∑ k ∈ range G.len, G.cR k *
        ((if (((j : ℤ) - (k * stride : ℕ)).natAbs) ≤ D
          then ∑ p ∈ range (m + 1), gtc G.aR η p (((((j : ℤ) - (k * stride : ℕ)) : ℤ) : ℝ) / Q) * u ^ p else 0) +
         (if j + k * stride ≤ D
          then ∑ p ∈ range (m + 1), gtc G.aR η p (((j + k * stride : ℕ) : ℝ) / Q) * u ^ p else 0)) := by
    simp only [exB, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp_rw [mul_assoc, ← Finset.mul_sum]; congr 1
    simp_rw [add_mul, Finset.sum_add_distrib]
    congr 1 <;> (split_ifs <;> simp)
  have h1 : |G.spatial ((j : ℝ) / Q + η * u) - ∑ p ∈ range (m + 1), exB p * u ^ p| ≤
      2 * L1 * (ecoef A B (m + 1) + Real.exp (-π * G.aR * (((D : ℝ) + 1) / Q - η) ^ 2)) := by
    rw [hex_swap]; unfold SGroup.spatial gb; rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ k ∈ range G.len, |G.cR k| * (2 * (ecoef A B (m + 1) + Real.exp (-π * G.aR * (((D : ℝ) + 1) / Q - η) ^ 2))) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [← mul_sub, abs_mul, hs_eq k]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have e1 := single_gauss_win_err (j := (j : ℤ)) (s := ((k * stride : ℕ) : ℤ)) ha0 hQ hη hηQ hu hA hB (m := m)
          have e2 := single_gauss_win_err (j := (j : ℤ)) (s := -((k * stride : ℕ) : ℤ)) ha0 hQ hη hηQ hu hA hB (m := m)
          have hsub : ((j : ℤ) - -((k * stride : ℕ) : ℤ)) = ((j + k * stride : ℕ) : ℤ) := by push_cast; ring
          simp only [hsub, Int.natAbs_natCast, Int.cast_neg, Int.cast_natCast, neg_div, sub_neg_eq_add] at e2
          simp only [Int.cast_natCast] at e1
          rw [show (Real.exp (-π * G.aR * ((j : ℝ) / Q + η * u - (k * stride : ℕ) / Q) ^ 2) +
                Real.exp (-π * G.aR * ((j : ℝ) / Q + η * u + (k * stride : ℕ) / Q) ^ 2)) -
                ((if ((j : ℤ) - (k * stride : ℕ)).natAbs ≤ D then _ else 0) +
                 (if j + k * stride ≤ D then _ else 0)) =
              (Real.exp (-π * G.aR * ((j : ℝ) / Q + η * u - (k * stride : ℕ) / Q) ^ 2) -
                if ((j : ℤ) - (k * stride : ℕ)).natAbs ≤ D then _ else 0) +
              (Real.exp (-π * G.aR * ((j : ℝ) / Q + η * u + (k * stride : ℕ) / Q) ^ 2) -
                if j + k * stride ≤ D then _ else 0) by ring]
          exact (abs_add_le _ _).trans ((add_le_add e1 e2).trans_eq (by ring))
      _ = (∑ k ∈ range G.len, |G.cR k|) * (2 * (ecoef A B (m + 1) + Real.exp (-π * G.aR * (((D : ℝ) + 1) / Q - η) ^ 2))) := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := by
          have hnn : 0 ≤ ecoef A B (m + 1) + Real.exp (-π * G.aR * (((D : ℝ) + 1) / Q - η) ^ 2) :=
            add_nonneg (ecoef_nonneg (le_trans (by positivity) hA) (le_trans (by positivity) hB) _) (Real.exp_nonneg _)
          nlinarith
  have h2 : |∑ p ∈ range (m + 1), exB p * u ^ p -
      ∑ p ∈ range (m + 1), (laneInt 80 (Bp p) (Bm p) t : ℝ) / 2 ^ 64 * u ^ p| ≤ ∑ p ∈ range (m + 1), δB p := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => ?_)
    rw [← sub_mul, abs_mul, abs_pow, abs_sub_comm]
    exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hu)).trans
      (hBp p (by have := Finset.mem_range.mp hp; omega))
  linarith [abs_sub_le (G.spatial ((j : ℝ) / Q + η * u))
    (∑ p ∈ range (m + 1), exB p * u ^ p)
    (∑ p ∈ range (m + 1), (laneInt 80 (Bp p) (Bm p) t : ℝ) / 2 ^ 64 * u ^ p)]


lemma env_taylor_sound {a η A B ylo y0 : ℝ} {mE : ℕ} {Ep Em : ℕ → ℕ} {δE : ℕ → ℝ}
    (ha : 0 < a) (hη : 0 ≤ η) (hylo : 0 ≤ ylo) (hy0 : ylo ≤ y0 - η)
    (hAb : ∀ x ∈ Set.Icc (y0 - η) (y0 + η), |2 * π * (1 / a) * x * η| ≤ A)
    (hBb : π * (1 / a) * η ^ 2 ≤ B)
    (t : ℕ)
    (hE : ∀ q ≤ mE, |(laneInt 80 (Ep q) (Em q) t : ℝ) / 2 ^ 64 -
        (2 / Real.sqrt a * Real.exp (-π * (1 / a) * y0 ^ 2) *
          ecoef (-2 * π * (1 / a) * y0 * η) (-π * (1 / a) * η ^ 2) q)| ≤ δE q)
    {u : ℝ} (hu : |u| ≤ 1) :
    |2 / Real.sqrt a * Real.exp (-π * (y0 + η * u) ^ 2 / a) -
      ∑ q ∈ range (mE + 1), (laneInt 80 (Ep q) (Em q) t : ℝ) / 2 ^ 64 * u ^ q| ≤
    (∑ q ∈ range (mE + 1), δE q) +
      2 / Real.sqrt a * Real.exp (-π * ylo ^ 2 / a) * ecoef A B (mE + 1) := by
  have hgt := gauss_taylor_err (a := 1 / a) (s := 0) (y0 := y0) (η := η) (A := A) (B := B) (dmin := ylo)
    (by positivity) hη hylo
    (fun x hx => by simpa [sub_zero] using hAb x hx) hBb
    (fun x hx => by rw [sub_zero, abs_of_nonneg (by linarith [hx.1])]; linarith [hx.1]) mE hu
  have hsc : 0 ≤ 2 / Real.sqrt a := by positivity
  have h1 := mul_le_mul_of_nonneg_left hgt hsc
  rw [← abs_of_nonneg hsc, ← abs_mul, abs_of_nonneg hsc, mul_sub, Finset.mul_sum] at h1
  have h2 : |∑ q ∈ range (mE + 1), 2 / Real.sqrt a * (Real.exp (-π * (1 / a) * (y0 - 0) ^ 2) *
        ecoef (-2 * π * (1 / a) * (y0 - 0) * η) (-π * (1 / a) * η ^ 2) q * u ^ q) -
      ∑ q ∈ range (mE + 1), (laneInt 80 (Ep q) (Em q) t : ℝ) / 2 ^ 64 * u ^ q| ≤ ∑ q ∈ range (mE + 1), δE q := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q hq => ?_)
    rw [show 2 / Real.sqrt a * (Real.exp (-π * (1 / a) * (y0 - 0) ^ 2) *
          ecoef (-2 * π * (1 / a) * (y0 - 0) * η) (-π * (1 / a) * η ^ 2) q * u ^ q) -
          (laneInt 80 (Ep q) (Em q) t : ℝ) / 2 ^ 64 * u ^ q =
        (2 / Real.sqrt a * Real.exp (-π * (1 / a) * y0 ^ 2) *
          ecoef (-2 * π * (1 / a) * y0 * η) (-π * (1 / a) * η ^ 2) q -
          (laneInt 80 (Ep q) (Em q) t : ℝ) / 2 ^ 64) * u ^ q by ring, abs_mul, abs_pow, abs_sub_comm]
    exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hu)).trans
      (hE q (by have := Finset.mem_range.mp hq; omega))
  simp only [sub_zero, show -π * (1 / a) * (y0 + η * u) ^ 2 = -π * (y0 + η * u) ^ 2 / a by ring,
    show -π * (1 / a) * ylo ^ 2 = -π * ylo ^ 2 / a by ring] at h1
  have htri := abs_sub_le (2 / Real.sqrt a * Real.exp (-π * (y0 + η * u) ^ 2 / a))
    (∑ q ∈ range (mE + 1), 2 / Real.sqrt a * (Real.exp (-π * (1 / a) * (y0 - 0) ^ 2) *
      ecoef (-2 * π * (1 / a) * (y0 - 0) * η) (-π * (1 / a) * η ^ 2) q * u ^ q))
    (∑ q ∈ range (mE + 1), (laneInt 80 (Ep q) (Em q) t : ℝ) / 2 ^ 64 * u ^ q)
  simp only [sub_zero] at htri h1 h2
  linarith

lemma g0_group_le {G : SGroup} {kCut : ℕ} {spHead cSum remL1 expTail : ℝ}
    (hk0 : G.k0 = 0) (hkc : kCut ≤ G.len) (ha : 0 ≤ G.aR) (hsd : 0 < G.sd)
    (hsp : ∑ k ∈ range kCut, 2 * G.cR k * Real.exp (-π * G.aR * (G.sR k) ^ 2) ≤ spHead)
    (hrem : ∑ k ∈ range G.len, (if kCut ≤ k then |G.cR k| else 0) ≤ remL1)
    (hexp : Real.exp (-π * G.aR * ((kCut : ℝ) / G.sd) ^ 2) ≤ expTail)
    (hft : (∑ k ∈ range G.len, G.cR k) * (2 / Real.sqrt G.aR) ≤ cSum) :
    gsum G.toTriples 0 ≤ spHead + 2 * remL1 * expTail + cSum := by
  rw [G.gsum_eq]; unfold SGroup.spatial SGroup.fourier gb gbh
  have hsp_eq : ∑ k ∈ range G.len, G.cR k * (Real.exp (-π * G.aR * (0 - G.sR k) ^ 2) + Real.exp (-π * G.aR * (0 + G.sR k) ^ 2)) =
      ∑ k ∈ range G.len, 2 * G.cR k * Real.exp (-π * G.aR * (G.sR k) ^ 2) :=
    Finset.sum_congr rfl fun k _ => by ring_nf
  have hft_eq : ∑ k ∈ range G.len, G.cR k * (2 / Real.sqrt G.aR * Real.exp (-π * 0 ^ 2 / G.aR) * Real.cos (2 * π * G.sR k * 0)) =
      (∑ k ∈ range G.len, G.cR k) * (2 / Real.sqrt G.aR) := by
    simp [Finset.sum_mul]
  rw [hsp_eq, hft_eq]
  have hsplit : ∑ k ∈ range G.len, 2 * G.cR k * Real.exp (-π * G.aR * (G.sR k) ^ 2) =
      (∑ k ∈ range kCut, 2 * G.cR k * Real.exp (-π * G.aR * (G.sR k) ^ 2)) +
      (∑ k ∈ range G.len, if kCut ≤ k then 2 * G.cR k * Real.exp (-π * G.aR * (G.sR k) ^ 2) else 0) := by
    rw [← Finset.sum_filter (p := fun k => kCut ≤ k), ← Finset.sum_filter_add_sum_filter_not (range G.len) (fun k => kCut ≤ k)]
    rw [add_comm]; congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hsplit]
  have htail : ∑ k ∈ range G.len, (if kCut ≤ k then 2 * G.cR k * Real.exp (-π * G.aR * (G.sR k) ^ 2) else 0) ≤
      2 * remL1 * expTail := by
    calc _ ≤ ∑ k ∈ range G.len, (if kCut ≤ k then |G.cR k| else 0) * (2 * expTail) := by
          refine Finset.sum_le_sum fun k _ => ?_
          split_ifs with hk
          · have hs : ((kCut : ℝ) / G.sd) ≤ G.sR k := by
              simp only [SGroup.sR, hk0, Nat.zero_add]; exact div_le_div_of_nonneg_right (by exact_mod_cast hk) (by positivity)
            have hsq : ((kCut : ℝ) / G.sd) ^ 2 ≤ (G.sR k) ^ 2 := pow_le_pow_left₀ (by positivity) hs 2
            have he : Real.exp (-π * G.aR * (G.sR k) ^ 2) ≤ expTail := by
              refine (Real.exp_le_exp.mpr ?_).trans hexp
              have : 0 ≤ π * G.aR := by positivity
              nlinarith
            have hc := le_abs_self (G.cR k)
            nlinarith [Real.exp_pos (-π * G.aR * (G.sR k) ^ 2), abs_nonneg (G.cR k)]
          · simp
      _ = (∑ k ∈ range G.len, if kCut ≤ k then |G.cR k| else 0) * (2 * expTail) := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := by
          have : 0 ≤ expTail := le_trans (Real.exp_nonneg _) hexp
          nlinarith
  linarith

end SignUnc.Swar
