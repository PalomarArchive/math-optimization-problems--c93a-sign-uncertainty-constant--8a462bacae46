module


public import SUCert.SwarChunk
public import SignUnc.SwarCert

@[expose] public section

namespace SignUnc.Swar

open Finset BigOperators Real Complex


lemma laneMask_eq (k : Nat) : laneMask k = 2 ^ k - 1 := by
  simp [laneMask, shiftLeft_one_eq]

lemma and_laneMask (X k : Nat) : X &&& laneMask k = X % 2 ^ k := by
  rw [laneMask_eq, Nat.and_two_pow_sub_one_eq_mod]

lemma testBit_laneMask (k b : Nat) : (laneMask k).testBit b = decide (b < k) := by
  rw [laneMask_eq, Nat.testBit_two_pow_sub_one]

lemma lane_and_laneMask_mul (W n X j : Nat) (hj : j < n) :
    lane W (X &&& laneMask (n * W)) j = lane W X j := by
  apply Nat.eq_of_testBit_eq; intro b
  simp only [lane, Nat.testBit_and, Nat.testBit_shiftRight, testBit_laneMask]
  by_cases hb : b < W
  · have h1 : j * W + b < n * W := by
      have : (j + 1) * W ≤ n * W := Nat.mul_le_mul_right W hj
      nlinarith
    simp [hb, h1]
  · simp [hb]

lemma lane_shiftRight_mul (W off X j : Nat) :
    lane W (X >>> (off * W)) j = lane W X (off + j) := by
  apply Nat.eq_of_testBit_eq; intro b
  simp only [lane, Nat.testBit_and, Nat.testBit_shiftRight, Nat.add_mul, Nat.add_assoc]

lemma lane_sliceL (W off n X j : Nat) (hj : j < n) :
    lane W (sliceL W off n X) j = lane W X (off + j) := by
  unfold sliceL
  rw [lane_and_laneMask_mul W n _ j hj, lane_shiftRight_mul]

lemma laneInt_sliceL (W off n Xp Xm j : Nat) (hj : j < n) :
    laneInt W (sliceL W off n Xp) (sliceL W off n Xm) j = laneInt W Xp Xm (off + j) := by
  simp [laneInt, lane_sliceL W off n _ j hj]

lemma laneInt_shiftRight_mul (W off Xp Xm j : Nat) :
    laneInt W (Xp >>> (off * W)) (Xm >>> (off * W)) j = laneInt W Xp Xm (off + j) := by
  simp [laneInt, lane_shiftRight_mul]

lemma lane_add_disjoint {W k A B m : Nat} (hA : A < 2 ^ (k * W)) :
    lane W (A + (B <<< (k * W))) m = if m < k then lane W A m else lane W B (m - k) := by
  have hdisj : A + (B <<< (k * W)) = A + B * 2 ^ (k * W) := by rw [Nat.shiftLeft_eq]
  rw [hdisj, lane_eq_div_mod]
  by_cases hm : m < k
  · simp only [hm, ↓reduceIte, lane_eq_div_mod]
    have hsplit : k * W = m * W + (k - m) * W := by rw [← Nat.add_mul, Nat.add_sub_of_le hm.le]
    rw [hsplit, pow_add, show A + B * (2 ^ (m * W) * 2 ^ ((k - m) * W)) = A + 2 ^ (m * W) * (B * 2 ^ ((k - m) * W)) by ring,
        Nat.add_mul_div_left _ _ (by positivity)]
    have hkm : (k - m) * W = W + (k - m - 1) * W := by
      have : k - m = 1 + (k - m - 1) := by omega
      calc (k - m) * W = (1 + (k - m - 1)) * W := by congr 1
        _ = W + (k - m - 1) * W := by ring
    rw [hkm, pow_add, show A / 2 ^ (m * W) + B * (2 ^ W * 2 ^ ((k - m - 1) * W)) =
        A / 2 ^ (m * W) + 2 ^ W * (B * 2 ^ ((k - m - 1) * W)) by ring, Nat.add_mul_mod_self_left]
  · simp only [hm, ↓reduceIte, lane_eq_div_mod]
    have hsplit : m * W = k * W + (m - k) * W := by rw [← Nat.add_mul, Nat.add_sub_of_le (by omega)]
    rw [hsplit, pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (by positivity),
        Nat.div_eq_of_lt hA, Nat.zero_add]

lemma sum_lt_shift {k W A B n : Nat} (hA : A < 2 ^ (k * W)) (hB : B < 2 ^ (n * W)) :
    A + (B <<< (k * W)) < 2 ^ ((k + n) * W) := by
  rw [Nat.shiftLeft_eq, Nat.add_mul, pow_add]
  have h1 : (B + 1) * 2 ^ (k * W) ≤ 2 ^ (n * W) * 2 ^ (k * W) := Nat.mul_le_mul_right _ hB
  nlinarith

lemma lane_shiftLeft_exact {W c X : Nat} (m : Nat) :
    lane W (X <<< (c * W)) m = if m < c then 0 else lane W X (m - c) := by
  have h := lane_add_disjoint (W := W) (k := c) (A := 0) (B := X) (m := m) (by positivity)
  simpa [lane_zero] using h

lemma lane_of_lt_widen {Wa Wb X : Nat} (hW : Wa ≤ Wb) :
    X &&& laneMask Wa < 2 ^ Wb ∧ lane Wb (X &&& laneMask Wa) 0 = lane Wa X 0 := by
  have hlt : X &&& laneMask Wa < 2 ^ Wa := by rw [and_laneMask]; exact Nat.mod_lt _ (by positivity)
  have hltb : X &&& laneMask Wa < 2 ^ Wb := lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) hW)
  refine ⟨hltb, ?_⟩
  simp only [lane_eq_div_mod, Nat.zero_mul, Nat.pow_zero, Nat.div_one, and_laneMask]
  rw [Nat.mod_eq_of_lt (by simpa [and_laneMask] using hltb)]


lemma widenTreeAux_spec (Wa Wb : Nat) (hW : Wa ≤ Wb) :
    ∀ (fuel n X : Nat), n ≤ 2 ^ fuel →
      widenTreeAux Wa Wb fuel n X < 2 ^ (n * Wb) ∧
      ∀ m < n, lane Wb (widenTreeAux Wa Wb fuel n X) m = lane Wa X m
  | _, 0, _, _ => by simp [widenTreeAux]
  | 0, n + 1, X, hn => by
    have hn0 : n = 0 := by simp at hn; omega
    subst hn0; simp only [widenTreeAux, Nat.zero_add, Nat.one_mul]
    obtain ⟨hlt, hl⟩ := lane_of_lt_widen (X := X) hW
    exact ⟨hlt, fun m hm => by (have hm0 : m = 0 := by omega); subst hm0; exact hl⟩
  | fuel + 1, n + 1, X, hn => by
    unfold widenTreeAux
    by_cases hn1 : n + 1 == 1
    · simp only [hn1, ↓reduceIte]
      have hn0 : n = 0 := by simp at hn1; omega
      subst hn0; simp only [Nat.zero_add, Nat.one_mul]
      obtain ⟨hlt, hl⟩ := lane_of_lt_widen (X := X) hW
      exact ⟨hlt, fun m hm => by (have hm0 : m = 0 := by omega); subst hm0; exact hl⟩
    · simp only [hn1, Bool.false_eq_true, ↓reduceIte]
      have hh : (n + 1) >>> 1 = (n + 1) / 2 := Nat.shiftRight_eq_div_pow _ 1
      have hp : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
      have hh1 : (n + 1) >>> 1 ≤ 2 ^ fuel := by omega
      have hh2 : n + 1 - (n + 1) >>> 1 ≤ 2 ^ fuel := by omega
      have ⟨hlo_lt, hlo⟩ := widenTreeAux_spec Wa Wb hW fuel _ (X &&& laneMask (((n + 1) >>> 1) * Wa)) hh1
      have ⟨hhi_lt, hhi⟩ := widenTreeAux_spec Wa Wb hW fuel _ (X >>> (((n + 1) >>> 1) * Wa)) hh2
      have hadd : (n + 1) >>> 1 + (n + 1 - (n + 1) >>> 1) = n + 1 := by omega
      constructor
      · have hs := sum_lt_shift hlo_lt hhi_lt; rwa [hadd] at hs
      · intro m hm
        rw [lane_add_disjoint hlo_lt]
        split_ifs with hmh
        · rw [hlo m hmh, lane_and_laneMask_mul _ _ _ m hmh]
        · rw [hhi (m - (n + 1) >>> 1) (by omega), lane_shiftRight_mul, Nat.add_sub_of_le (by omega)]

lemma revWidenTreeAux_spec (Wa Wb : Nat) (hW : Wa ≤ Wb) :
    ∀ (fuel n X : Nat), n ≤ 2 ^ fuel →
      revWidenTreeAux Wa Wb fuel n X < 2 ^ (n * Wb) ∧
      ∀ m < n, lane Wb (revWidenTreeAux Wa Wb fuel n X) m = lane Wa X (n - 1 - m)
  | _, 0, _, _ => by simp [revWidenTreeAux]
  | 0, n + 1, X, hn => by
    have hn0 : n = 0 := by simp at hn; omega
    subst hn0; simp only [revWidenTreeAux, Nat.zero_add, Nat.one_mul]
    obtain ⟨hlt, hl⟩ := lane_of_lt_widen (X := X) hW
    exact ⟨hlt, fun m hm => by (have hm0 : m = 0 := by omega); subst hm0; simpa using hl⟩
  | fuel + 1, n + 1, X, hn => by
    unfold revWidenTreeAux
    by_cases hn1 : n + 1 == 1
    · simp only [hn1, ↓reduceIte]
      have hn0 : n = 0 := by simp at hn1; omega
      subst hn0; simp only [Nat.zero_add, Nat.one_mul]
      obtain ⟨hlt, hl⟩ := lane_of_lt_widen (X := X) hW
      exact ⟨hlt, fun m hm => by (have hm0 : m = 0 := by omega); subst hm0; simpa using hl⟩
    · simp only [hn1, Bool.false_eq_true, ↓reduceIte]
      have hh : (n + 1) >>> 1 = (n + 1) / 2 := Nat.shiftRight_eq_div_pow _ 1
      have hp : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
      have hh1 : (n + 1) >>> 1 ≤ 2 ^ fuel := by omega
      have hh2 : n + 1 - (n + 1) >>> 1 ≤ 2 ^ fuel := by omega
      have ⟨hlo_lt, hlo⟩ := revWidenTreeAux_spec Wa Wb hW fuel _ (X &&& laneMask (((n + 1) >>> 1) * Wa)) hh1
      have ⟨hhi_lt, hhi⟩ := revWidenTreeAux_spec Wa Wb hW fuel _ (X >>> (((n + 1) >>> 1) * Wa)) hh2
      have hadd : (n + 1 - (n + 1) >>> 1) + (n + 1) >>> 1 = n + 1 := by omega
      constructor
      · have hs := sum_lt_shift hhi_lt hlo_lt; rwa [hadd] at hs
      · intro m hm
        rw [lane_add_disjoint hhi_lt]
        split_ifs with hmh
        · rw [hhi m hmh, lane_shiftRight_mul]
          congr 1; omega
        · rw [hlo (m - (n + 1 - (n + 1) >>> 1)) (by omega), lane_and_laneMask_mul _ _ _ _ (by omega)]
          congr 1; omega

lemma scatterTreeAux_spec (Ws Wc stride cShift : Nat) (hst : 0 < stride) (hW : Ws + cShift ≤ Wc) :
    ∀ (fuel n X : Nat), n ≤ 2 ^ fuel →
      scatterTreeAux Ws Wc stride cShift fuel n X < 2 ^ (n * stride * Wc) ∧
      ∀ m < n * stride,
        lane Wc (scatterTreeAux Ws Wc stride cShift fuel n X) m =
          if m % stride = 0 then lane Ws X (m / stride) <<< cShift else 0
  | _, 0, _, _ => by simp [scatterTreeAux]
  | 0, n + 1, X, hn => by
    have hn0 : n = 0 := by simp at hn; omega
    subst hn0; simp only [scatterTreeAux, Nat.zero_add, Nat.one_mul, Nat.shiftLeft_eq]
    have hlt1 : (X &&& laneMask Ws) * 2 ^ cShift < 2 ^ (Ws + cShift) := by
      rw [and_laneMask, pow_add]
      exact Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (by positivity)) (by positivity)
    have hltc : (X &&& laneMask Ws) * 2 ^ cShift < 2 ^ Wc :=
      lt_of_lt_of_le hlt1 (Nat.pow_le_pow_right (by omega) hW)
    refine ⟨lt_of_lt_of_le hltc (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_left Wc hst)), ?_⟩
    intro m hm
    by_cases hm0 : m = 0
    · subst hm0; simp only [Nat.zero_mod, ↓reduceIte, Nat.zero_div, lane_eq_div_mod, Nat.zero_mul,
        Nat.pow_zero, Nat.div_one, and_laneMask]
      exact Nat.mod_eq_of_lt (by simpa [and_laneMask] using hltc)
    · have hmod : m % stride ≠ 0 := by rw [Nat.mod_eq_of_lt hm]; exact hm0
      simp only [hmod, ↓reduceIte]
      exact lane_of_lt_pow (L := 1) (by simpa using hltc) (by omega)
  | fuel + 1, n + 1, X, hn => by
    unfold scatterTreeAux
    by_cases hn1 : n + 1 == 1
    · simp only [hn1, ↓reduceIte]
      have hn0 : n = 0 := by simp at hn1; omega
      subst hn0; simp only [Nat.zero_add, Nat.one_mul, Nat.shiftLeft_eq]
      have hlt1 : (X &&& laneMask Ws) * 2 ^ cShift < 2 ^ (Ws + cShift) := by
        rw [and_laneMask, pow_add]
        exact Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (by positivity)) (by positivity)
      have hltc : (X &&& laneMask Ws) * 2 ^ cShift < 2 ^ Wc :=
        lt_of_lt_of_le hlt1 (Nat.pow_le_pow_right (by omega) hW)
      refine ⟨lt_of_lt_of_le hltc (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_left Wc hst)), ?_⟩
      intro m hm
      by_cases hm0 : m = 0
      · subst hm0; simp only [Nat.zero_mod, ↓reduceIte, Nat.zero_div, lane_eq_div_mod, Nat.zero_mul,
          Nat.pow_zero, Nat.div_one, and_laneMask]
        exact Nat.mod_eq_of_lt (by simpa [and_laneMask] using hltc)
      · have hmod : m % stride ≠ 0 := by rw [Nat.mod_eq_of_lt hm]; exact hm0
        simp only [hmod, ↓reduceIte]
        exact lane_of_lt_pow (L := 1) (by simpa using hltc) (by omega)
    · simp only [hn1, Bool.false_eq_true, ↓reduceIte]
      have hh : (n + 1) >>> 1 = (n + 1) / 2 := Nat.shiftRight_eq_div_pow _ 1
      have hp : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
      have hh1 : (n + 1) >>> 1 ≤ 2 ^ fuel := by omega
      have hh2 : n + 1 - (n + 1) >>> 1 ≤ 2 ^ fuel := by omega
      set h := (n + 1) >>> 1
      have ⟨hlo_lt, hlo⟩ := scatterTreeAux_spec Ws Wc stride cShift hst hW fuel h (X &&& laneMask (h * Ws)) hh1
      have ⟨hhi_lt, hhi⟩ := scatterTreeAux_spec Ws Wc stride cShift hst hW fuel (n + 1 - h) (X >>> (h * Ws)) hh2
      have hadd : h * stride + (n + 1 - h) * stride = (n + 1) * stride := by rw [← Nat.add_mul]; congr 1; omega
      constructor
      · have hs := sum_lt_shift hlo_lt hhi_lt; rwa [hadd] at hs
      · intro m hm
        rw [lane_add_disjoint hlo_lt]
        by_cases hmh : m < h * stride
        · simp only [hmh, ↓reduceIte]; rw [hlo m hmh]
          have hd : m / stride < h := (Nat.div_lt_iff_lt_mul hst).mpr hmh
          split_ifs
          · rw [lane_and_laneMask_mul _ _ _ _ hd]
          · rfl
        · simp only [hmh, ↓reduceIte]; rw [hhi (m - h * stride) (by omega)]
          have hge : h * stride ≤ m := by omega
          have hm_mod : (m - h * stride) % stride = m % stride := by
            have := Nat.add_mul_mod_self_right (m - h * stride) h stride
            rw [Nat.sub_add_cancel hge] at this; exact this.symm
          have hm_div : (m - h * stride) / stride = m / stride - h := by
            rw [Nat.mul_comm h stride, Nat.sub_mul_div]
          have hdh : h ≤ m / stride := (Nat.le_div_iff_mul_le hst).mpr hge
          rw [hm_mod, hm_div, lane_shiftRight_mul, Nat.add_sub_of_le hdh]

lemma chirpKerFast_spec {Ws Wc shift lenOut x : Nat}
    (hW : Ws ≤ Wc) (hlo : 1 ≤ lenOut) (h1 : shift + 1 ≤ 2 ^ 20) (h2 : lenOut - 1 ≤ 2 ^ 20) :
    chirpKerFast Ws Wc shift lenOut x < 2 ^ ((shift + lenOut) * Wc) ∧
    ∀ m < shift + lenOut,
      lane Wc (chirpKerFast Ws Wc shift lenOut x) m = lane Ws x (((m : Int) - shift).natAbs) := by
  unfold chirpKerFast widenTree revWidenTree
  obtain ⟨hl_lt, hl⟩ := revWidenTreeAux_spec Ws Wc hW 20 (shift + 1) x h1
  obtain ⟨hr_lt, hr⟩ := widenTreeAux_spec Ws Wc hW 20 (lenOut - 1) (x >>> Ws) h2
  have hadd : shift + 1 + (lenOut - 1) = shift + lenOut := by omega
  constructor
  · have hs := sum_lt_shift hl_lt hr_lt; rwa [hadd] at hs
  · intro m hm
    rw [lane_add_disjoint hl_lt]
    split_ifs with hms
    · rw [hl m hms]; congr 1; omega
    · rw [hr (m - (shift + 1)) (by omega), lane_shiftRight]; congr 1; omega

lemma mirrorKerFast_spec {Ws Wc D : Nat} {odd : Bool} {kp km : Nat}
    (hW : Ws ≤ Wc) (hD : D + 1 ≤ 2 ^ 20) :
    (mirrorKerFast Ws Wc D odd kp km).1 < 2 ^ ((2 * D + 1) * Wc) ∧
    (mirrorKerFast Ws Wc D odd kp km).2 < 2 ^ ((2 * D + 1) * Wc) ∧
    ∀ m < 2 * D + 1,
      lane Wc (mirrorKerFast Ws Wc D odd kp km).1 m =
        (if m < D then if odd then lane Ws km (D - m) else lane Ws kp (D - m) else lane Ws kp (m - D)) ∧
      lane Wc (mirrorKerFast Ws Wc D odd kp km).2 m =
        (if m < D then if odd then lane Ws kp (D - m) else lane Ws km (D - m) else lane Ws km (m - D)) := by
  unfold mirrorKerFast widenTree revWidenTree
  obtain ⟨hpp_lt, hpp⟩ := widenTreeAux_spec Ws Wc hW 20 (D + 1) kp hD
  obtain ⟨hpm_lt, hpm⟩ := widenTreeAux_spec Ws Wc hW 20 (D + 1) km hD
  obtain ⟨hnp_lt, hnp⟩ := revWidenTreeAux_spec Ws Wc hW 20 D (if odd then km >>> Ws else kp >>> Ws) (by omega)
  obtain ⟨hnm_lt, hnm⟩ := revWidenTreeAux_spec Ws Wc hW 20 D (if odd then kp >>> Ws else km >>> Ws) (by omega)
  have hadd : D + (D + 1) = 2 * D + 1 := by omega
  refine ⟨by have := sum_lt_shift hnp_lt hpp_lt; rwa [hadd] at this,
          by have := sum_lt_shift hnm_lt hpm_lt; rwa [hadd] at this, fun m hm => ?_⟩
  rw [lane_add_disjoint hnp_lt, lane_add_disjoint hnm_lt]
  by_cases hmd : m < D
  · simp only [hmd, ↓reduceIte]; rw [hnp m hmd, hnm m hmd]
    cases odd <;> simp only [Bool.false_eq_true, ↓reduceIte, lane_shiftRight] <;>
      exact ⟨by congr 1; omega, by congr 1; omega⟩
  · simp only [hmd, ↓reduceIte]; exact ⟨hpp (m - D) (by omega), hpm (m - D) (by omega)⟩


theorem checkShiftChk_sound (cs Wa Wz P tol : Nat) :
    ∀ (c off rem ap am zp zm : Nat),
      checkShiftChk cs Wa Wz (laneMask Wa) (laneMask Wz) P tol c off rem ap am zp zm = true →
      ∀ j, off ≤ j → j < off + rem → |laneInt Wa ap am j - laneInt Wz zp zm j * (2 ^ P : Int)| ≤ tol
  | 0, _, rem, _, _, _, _, h, j, h1, h2 => by simp [checkShiftChk] at h; omega
  | c + 1, off, rem, ap, am, zp, zm, h, j, h1, h2 => by
    unfold checkShiftChk at h
    by_cases hr : rem == 0
    · simp at hr; omega
    · simp only [hr, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
      set k := min cs rem
      by_cases hj : j < off + k
      · have hs := checkShiftW_sound Wa Wz P tol k _ _ _ _ h.1 (j - off) (by omega)
        rwa [laneInt_sliceL Wa off k _ _ _ (by omega), laneInt_sliceL Wz off k _ _ _ (by omega),
             Nat.add_sub_of_le h1] at hs
      · exact checkShiftChk_sound cs Wa Wz P tol c (off + k) (rem - k) ap am zp zm h.2 j (by omega) (by omega)

theorem checkReCMulChk_sound (cs Wa Wb Wz P tol : Nat) :
    ∀ (c off rem arp arm aip aim brp brm bip bim zrp zrm : Nat),
      checkReCMulChk cs Wa Wb Wz (laneMask Wa) (laneMask Wb) (laneMask Wz) P tol c off rem
        arp arm aip aim brp brm bip bim zrp zrm = true →
      ∀ j, off ≤ j → j < off + rem →
        |(laneInt Wa arp arm j * laneInt Wb brp brm j - laneInt Wa aip aim j * laneInt Wb bip bim j) -
          laneInt Wz zrp zrm j * (2 ^ P : Int)| ≤ tol
  | 0, _, rem, _, _, _, _, _, _, _, _, _, _, h, j, h1, h2 => by simp [checkReCMulChk] at h; omega
  | c + 1, off, rem, arp, arm, aip, aim, brp, brm, bip, bim, zrp, zrm, h, j, h1, h2 => by
    unfold checkReCMulChk at h
    by_cases hr : rem == 0
    · simp at hr; omega
    · simp only [hr, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
      set k := min cs rem
      by_cases hj : j < off + k
      · have hs := checkReCMulStreamW_sound Wa Wb Wz P tol k _ _ _ _ _ _ _ _ _ _ h.1 (j - off) (by omega)
        simp only [laneInt_sliceL _ off k _ _ (j - off) (by omega), Nat.add_sub_of_le h1] at hs
        exact hs
      · exact checkReCMulChk_sound cs Wa Wb Wz P tol c (off + k) (rem - k) _ _ _ _ _ _ _ _ _ _ h.2 j (by omega) (by omega)

theorem checkMulChk_sound (cs Wa Wb Wz P tol : Nat) :
    ∀ (c off rem ap am bp bm zp zm : Nat),
      checkMulChk cs Wa Wb Wz (laneMask Wa) (laneMask Wb) (laneMask Wz) P tol c off rem ap am bp bm zp zm = true →
      ∀ j, off ≤ j → j < off + rem →
        |laneInt Wa ap am j * laneInt Wb bp bm j - laneInt Wz zp zm j * (2 ^ P : Int)| ≤ tol
  | 0, _, rem, _, _, _, _, _, _, h, j, h1, h2 => by simp [checkMulChk] at h; omega
  | c + 1, off, rem, ap, am, bp, bm, zp, zm, h, j, h1, h2 => by
    unfold checkMulChk at h
    by_cases hr : rem == 0
    · simp at hr; omega
    · simp only [hr, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
      set k := min cs rem
      by_cases hj : j < off + k
      · have hs := checkMulStreamW_sound Wa Wb Wz P tol k _ _ _ _ _ _ h.1 (j - off) (by omega)
        simp only [laneInt_sliceL _ off k _ _ (j - off) (by omega), Nat.add_sub_of_le h1] at hs
        exact hs
      · exact checkMulChk_sound cs Wa Wb Wz P tol c (off + k) (rem - k) _ _ _ _ _ _ h.2 j (by omega) (by omega)

theorem checkCMulChk_sound (cs Wa Wb Wz P tol : Nat) :
    ∀ (c off rem arp arm aip aim brp brm bip bim zrp zrm zip_ zim : Nat),
      checkCMulChk cs Wa Wb Wz (laneMask Wa) (laneMask Wb) (laneMask Wz) P tol c off rem
        arp arm aip aim brp brm bip bim zrp zrm zip_ zim = true →
      ∀ j, off ≤ j → j < off + rem →
        |(laneInt Wa arp arm j * laneInt Wb brp brm j - laneInt Wa aip aim j * laneInt Wb bip bim j) -
          laneInt Wz zrp zrm j * (2 ^ P : Int)| ≤ tol ∧
        |(laneInt Wa arp arm j * laneInt Wb bip bim j + laneInt Wa aip aim j * laneInt Wb brp brm j) -
          laneInt Wz zip_ zim j * (2 ^ P : Int)| ≤ tol
  | 0, _, rem, _, _, _, _, _, _, _, _, _, _, _, _, h, j, h1, h2 => by simp [checkCMulChk] at h; omega
  | c + 1, off, rem, arp, arm, aip, aim, brp, brm, bip, bim, zrp, zrm, zip_, zim, h, j, h1, h2 => by
    unfold checkCMulChk at h
    by_cases hr : rem == 0
    · simp at hr; omega
    · simp only [hr, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
      set k := min cs rem
      by_cases hj : j < off + k
      · have hs := checkCMulStreamW_sound Wa Wb Wz P tol k _ _ _ _ _ _ _ _ _ _ _ _ h.1 (j - off) (by omega)
        simp only [laneInt_sliceL _ off k _ _ (j - off) (by omega), Nat.add_sub_of_le h1] at hs
        exact hs
      · exact checkCMulChk_sound cs Wa Wb Wz P tol c (off + k) (rem - k) _ _ _ _ _ _ _ _ _ _ _ _ h.2 j (by omega) (by omega)

theorem checkScaleConstChk_sound (cs Wa Wz cp cm P tol : Nat) :
    ∀ (c off rem ap am zp zm : Nat),
      checkScaleConstChk cs Wa Wz (laneMask Wa) (laneMask Wz) cp cm P tol c off rem ap am zp zm = true →
      ∀ j, off ≤ j → j < off + rem →
        |laneInt Wa ap am j * ((cp : Int) - cm) - laneInt Wz zp zm j * (2 ^ P : Int)| ≤ tol
  | 0, _, rem, _, _, _, _, h, j, h1, h2 => by simp [checkScaleConstChk] at h; omega
  | c + 1, off, rem, ap, am, zp, zm, h, j, h1, h2 => by
    unfold checkScaleConstChk at h
    by_cases hr : rem == 0
    · simp at hr; omega
    · simp only [hr, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
      set k := min cs rem
      by_cases hj : j < off + k
      · have hs := checkScaleConstW_sound Wa Wz cp cm P tol k _ _ _ _ h.1 (j - off) (by omega)
        simp only [laneInt_sliceL _ off k _ _ (j - off) (by omega), Nat.add_sub_of_le h1] at hs
        exact hs
      · exact checkScaleConstChk_sound cs Wa Wz cp cm P tol c (off + k) (rem - k) _ _ _ _ h.2 j (by omega) (by omega)

theorem checkCScaleConstChk_sound (cs Wa Wz crp crm cip cim P tol : Nat) :
    ∀ (c off rem arp arm aip aim zrp zrm zip_ zim : Nat),
      checkCScaleConstChk cs Wa Wz (laneMask Wa) (laneMask Wz) crp crm cip cim P tol c off rem
        arp arm aip aim zrp zrm zip_ zim = true →
      ∀ j, off ≤ j → j < off + rem →
        |(laneInt Wa arp arm j * ((crp : Int) - crm) - laneInt Wa aip aim j * ((cip : Int) - cim)) -
          laneInt Wz zrp zrm j * (2 ^ P : Int)| ≤ tol ∧
        |(laneInt Wa arp arm j * ((cip : Int) - cim) + laneInt Wa aip aim j * ((crp : Int) - crm)) -
          laneInt Wz zip_ zim j * (2 ^ P : Int)| ≤ tol
  | 0, _, rem, _, _, _, _, _, _, _, _, h, j, h1, h2 => by simp [checkCScaleConstChk] at h; omega
  | c + 1, off, rem, arp, arm, aip, aim, zrp, zrm, zip_, zim, h, j, h1, h2 => by
    unfold checkCScaleConstChk at h
    by_cases hr : rem == 0
    · simp at hr; omega
    · simp only [hr, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
      set k := min cs rem
      by_cases hj : j < off + k
      · have hs := checkCScaleConstW_sound Wa Wz crp crm cip cim P tol k _ _ _ _ _ _ _ _ h.1 (j - off) (by omega)
        simp only [laneInt_sliceL _ off k _ _ (j - off) (by omega), Nat.add_sub_of_le h1] at hs
        exact hs
      · exact checkCScaleConstChk_sound cs Wa Wz crp crm cip cim P tol c (off + k) (rem - k) _ _ _ _ _ _ _ _ h.2 j (by omega) (by omega)

theorem checkEserChk_sound (cs W P p2 tol alStepP alStepM twoBeP twoBeM : Nat) :
    ∀ (c off rem : Nat) (idx0 : Int) (e0p e0m e1p e1m e2p e2m : Nat),
      checkEserChk cs W (laneMask W) P p2 tol alStepP alStepM twoBeP twoBeM c off rem
        idx0 e0p e0m e1p e1m e2p e2m = true →
      ∀ j, off ≤ j → j < off + rem →
        |((idx0 + ((j - off : Nat) : Int)) * ((alStepP : Int) - alStepM)) * laneInt W e1p e1m j +
          ((twoBeP : Int) - twoBeM) * laneInt W e0p e0m j -
          (p2 : Int) * laneInt W e2p e2m j * (2 ^ P : Int)| ≤ tol
  | 0, _, rem, _, _, _, _, _, _, _, h, j, h1, h2 => by simp [checkEserChk] at h; omega
  | c + 1, off, rem, idx0, e0p, e0m, e1p, e1m, e2p, e2m, h, j, h1, h2 => by
    unfold checkEserChk at h
    by_cases hr : rem == 0
    · simp at hr; omega
    · simp only [hr, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
      set k := min cs rem
      by_cases hj : j < off + k
      · have hs := checkEserStream_sound W P p2 tol alStepP alStepM twoBeP twoBeM k idx0 _ _ _ _ _ _ h.1 (j - off) (by omega)
        simp only [laneInt_sliceL W off k _ _ (j - off) (by omega), Nat.add_sub_of_le h1] at hs
        exact hs
      · have hs := checkEserChk_sound cs W P p2 tol alStepP alStepM twoBeP twoBeM c (off + k) (rem - k)
          (idx0 + k) _ _ _ _ _ _ h.2 j (by omega) (by omega)
        have hidx : idx0 + (k : Int) + ((j - (off + k) : Nat) : Int) = idx0 + ((j - off : Nat) : Int) := by omega
        rwa [hidx] at hs


private lemma lane_mul_le {W nA nB B X Y : Nat}
    (hX : X < 2 ^ (nA * W)) (hbX : ∀ k < nA, lane W X k < 2 ^ B)
    (hY : Y < 2 ^ (nB * W)) (hbY : ∀ m < nB, lane W Y m < 2 ^ B)
    (hfit : nA * (2 ^ B * 2 ^ B) < 2 ^ W) (n : Nat) :
    lane W (X * Y) n ≤ nA * (2 ^ B * 2 ^ B) := by
  rw [lane_mul_conv hX hbX hY hbY hfit]
  calc _ ≤ ∑ k ∈ range nA, (2 ^ B * 2 ^ B) := by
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

theorem signed_mul_conv {Wc B nA nB shift ap am bp bm : Nat}
    (hW : 0 < Wc)
    (hap : ap < 2 ^ (nA * Wc)) (hbap : ∀ k < nA, lane Wc ap k < 2 ^ B)
    (ham : am < 2 ^ (nA * Wc)) (hbam : ∀ k < nA, lane Wc am k < 2 ^ B)
    (hbp : bp < 2 ^ (nB * Wc)) (hbbp : ∀ m < nB, lane Wc bp m < 2 ^ B)
    (hbm : bm < 2 ^ (nB * Wc)) (hbbm : ∀ m < nB, lane Wc bm m < 2 ^ B)
    (hfit : 2 * (nA * (2 ^ B * 2 ^ B)) < 2 ^ Wc) (j : Nat) :
    laneInt Wc ((ap * bp + am * bm) >>> (shift * Wc))
               ((ap * bm + am * bp) >>> (shift * Wc)) j =
      ∑ k ∈ range nA, ∑ m ∈ range nB,
        if k + m = shift + j then laneInt Wc ap am k * laneInt Wc bp bm m else 0 := by
  have hf1 : nA * (2 ^ B * 2 ^ B) < 2 ^ Wc := by omega
  have hL1 := fun n => lane_mul_le hap hbap hbp hbbp hf1 n
  have hL2 := fun n => lane_mul_le ham hbam hbm hbbm hf1 n
  have hL3 := fun n => lane_mul_le hap hbap hbm hbbm hf1 n
  have hL4 := fun n => lane_mul_le ham hbam hbp hbbp hf1 n
  rw [laneInt_shiftRight_mul, laneInt,
      lane_add_eq hW (fun n => by have := hL1 n; have := hL2 n; omega),
      lane_add_eq hW (fun n => by have := hL3 n; have := hL4 n; omega),
      lane_mul_conv hap hbap hbp hbbp hf1, lane_mul_conv ham hbam hbm hbbm hf1,
      lane_mul_conv hap hbap hbm hbbm hf1, lane_mul_conv ham hbam hbp hbbp hf1]
  push_cast
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_
  unfold laneInt; split_ifs <;> ring

lemma laneInt_add_eq {W Ap Am Bp Bm : Nat} (hW : 0 < W)
    (hp : ∀ n, lane W Ap n + lane W Bp n < 2 ^ W)
    (hm : ∀ n, lane W Am n + lane W Bm n < 2 ^ W) (n : Nat) :
    laneInt W (Ap + Bp) (Am + Bm) n = laneInt W Ap Am n + laneInt W Bp Bm n := by
  unfold laneInt
  rw [lane_add_eq hW hp n, lane_add_eq hW hm n]
  push_cast; ring

lemma scatterSymFast_spec {Ws Wc stride mOff cShift mirCnt n x : Nat}
    (hW0 : 0 < Wc) (hst : 0 < stride) (hW : Ws + cShift ≤ Wc) (hmir : mirCnt ≤ mOff / stride + 1)
    (hmn : mirCnt ≤ n) (hn : n ≤ 2 ^ 20)
    (hx : ∀ k < n, 2 * (lane Ws x k <<< cShift) < 2 ^ Wc) :
    scatterSymFast Ws Wc stride mOff cShift mirCnt n x < 2 ^ ((mOff + n * stride) * Wc) ∧
    ∀ m < mOff + n * stride,
      lane Wc (scatterSymFast Ws Wc stride mOff cShift mirCnt n x) m =
        (if mOff ≤ m ∧ (m - mOff) % stride = 0 then lane Ws x ((m - mOff) / stride) <<< cShift else 0) +
        (if 0 < mirCnt ∧ m ≤ mOff ∧ (mOff - m) % stride = 0 ∧ (mOff - m) / stride < mirCnt
          then lane Ws x ((mOff - m) / stride) <<< cShift else 0) := by
  unfold scatterSymFast scatterTree
  obtain ⟨hf_lt, hf⟩ := scatterTreeAux_spec Ws Wc stride cShift hst hW 20 n x hn
  have hfwd_lt : scatterTreeAux Ws Wc stride cShift 20 n x <<< (mOff * Wc) < 2 ^ ((mOff + n * stride) * Wc) := by
    have := sum_lt_shift (A := 0) (k := mOff) (W := Wc) (by positivity) hf_lt
    simpa using this
  have hfwd_lane : ∀ m, lane Wc (scatterTreeAux Ws Wc stride cShift 20 n x <<< (mOff * Wc)) m =
      if mOff ≤ m ∧ (m - mOff) % stride = 0 ∧ (m - mOff) / stride < n then
        lane Ws x ((m - mOff) / stride) <<< cShift else 0 := by
    intro m
    rw [lane_shiftLeft_exact]
    by_cases h1 : m < mOff
    · simp [h1, show ¬ mOff ≤ m by omega]
    · simp only [h1, ↓reduceIte, show mOff ≤ m by omega, true_and]
      by_cases h2 : m - mOff < n * stride
      · rw [hf (m - mOff) h2]
        have hd : (m - mOff) / stride < n := (Nat.div_lt_iff_lt_mul hst).mpr h2
        simp [hd]
      · rw [lane_of_lt_pow hf_lt (by omega)]
        have hd : ¬ (m - mOff) / stride < n := by
          intro hc; exact h2 ((Nat.div_lt_iff_lt_mul hst).mp hc)
        simp [hd]
  by_cases hmc : mirCnt == 0
  · simp only [hmc, ↓reduceIte]
    have hmc0 : mirCnt = 0 := by simp at hmc; exact hmc
    refine ⟨hfwd_lt, fun m hm => ?_⟩
    rw [hfwd_lane m]
    have hd : mOff ≤ m → (m - mOff) / stride < n := fun h => (Nat.div_lt_iff_lt_mul hst).mpr (by omega)
    by_cases h1 : mOff ≤ m
    · simp [hmc0, h1, hd h1]
    · simp [hmc0, h1]
  · simp only [hmc, Bool.false_eq_true, ↓reduceIte]
    have hmc_pos : 0 < mirCnt := by simp at hmc; omega
    have hms_le : (mirCnt - 1) * stride ≤ mOff := by
      have := Nat.mul_le_mul_right stride (show mirCnt - 1 ≤ mOff / stride by omega)
      exact this.trans (Nat.div_mul_le_self mOff stride)
    set base := mOff - (mirCnt - 1) * stride
    unfold revWidenTree
    obtain ⟨hrw_lt, hrw⟩ := revWidenTreeAux_spec Ws Ws (le_refl Ws) 20 mirCnt x (by omega)
    obtain ⟨hr_lt, hr⟩ := scatterTreeAux_spec Ws Wc stride cShift hst hW 20 mirCnt _ (by omega)
    set rev := scatterTreeAux Ws Wc stride cShift 20 mirCnt (revWidenTreeAux Ws Ws 20 mirCnt x)
    have hbase_end : base + mirCnt * stride = mOff + stride := by
      have : (mirCnt - 1) * stride + stride = mirCnt * stride := by
        calc (mirCnt - 1) * stride + stride = (mirCnt - 1) * stride + 1 * stride := by rw [Nat.one_mul]
          _ = (mirCnt - 1 + 1) * stride := (Nat.add_mul _ _ _).symm
          _ = mirCnt * stride := by rw [Nat.sub_add_cancel hmc_pos]
      omega
    have hrev_lt : rev <<< (base * Wc) < 2 ^ ((mOff + n * stride) * Wc) := by
      have h1 := sum_lt_shift (A := 0) (k := base) (W := Wc) (by positivity) hr_lt
      simp only [Nat.zero_add] at h1
      have h2 : base + mirCnt * stride ≤ mOff + n * stride := by
        have := Nat.mul_le_mul_right stride hmn; omega
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right Wc h2))
    have hrev_lane : ∀ m, lane Wc (rev <<< (base * Wc)) m =
        if m ≤ mOff ∧ (mOff - m) % stride = 0 ∧ (mOff - m) / stride < mirCnt then
          lane Ws x ((mOff - m) / stride) <<< cShift else 0 := by
      intro m
      rw [lane_shiftLeft_exact]
      by_cases hmb : m < base
      · simp only [hmb, ↓reduceIte]
        have hnot : ¬ (m ≤ mOff ∧ (mOff - m) % stride = 0 ∧ (mOff - m) / stride < mirCnt) := by
          rintro ⟨h1, h2, h3⟩
          have : mOff - m < mirCnt * stride := (Nat.div_lt_iff_lt_mul hst).mp h3
          have : (mirCnt - 1) * stride < mOff - m := by omega
          have : mirCnt - 1 ≤ (mOff - m) / stride := (Nat.le_div_iff_mul_le hst).mpr (by omega)
          have hq : (mOff - m) / stride = mirCnt - 1 := by omega
          have hdm := Nat.div_add_mod (mOff - m) stride
          rw [hq, h2, add_zero] at hdm; nlinarith
        simp [hnot]
      · simp only [hmb, ↓reduceIte]
        by_cases hmlt : m - base < mirCnt * stride
        · rw [hr (m - base) hmlt]
          have hd : (m - base) / stride < mirCnt := (Nat.div_lt_iff_lt_mul hst).mpr hmlt
          rw [hrw _ hd]
          by_cases hmo : m ≤ mOff
          · have hsum : (m - base) + (mOff - m) = (mirCnt - 1) * stride := by omega
            by_cases hrm : (m - base) % stride = 0
            · have hq1 := Nat.div_add_mod (m - base) stride
              rw [hrm, add_zero] at hq1
              have hdiff : mOff - m = (mirCnt - 1 - (m - base) / stride) * stride := by
                have hqle : (m - base) / stride ≤ mirCnt - 1 := by
                  have : (m - base) / stride * stride ≤ (mirCnt - 1) * stride := by nlinarith
                  exact Nat.le_of_mul_le_mul_right this hst
                rw [Nat.sub_mul]; rw [Nat.mul_comm stride ((m - base) / stride)] at hq1; omega
              have hlt_mc : mirCnt - 1 - (m - base) / stride < mirCnt :=
                lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hmc_pos Nat.one_pos)
              simp only [hrm, ↓reduceIte, hmo, true_and, hdiff, Nat.mul_mod_left,
                Nat.mul_div_cancel _ hst, hlt_mc]
            · have hrm2 : (mOff - m) % stride ≠ 0 := by
                intro hz
                have hq2 := Nat.div_add_mod (mOff - m) stride; rw [hz, add_zero] at hq2
                have hmod := congrArg (· % stride) hsum
                rw [Nat.mul_mod_left] at hmod
                rw [← hq2, Nat.add_mul_mod_self_left] at hmod
                exact hrm hmod
              simp [hrm, hmo, hrm2]
          · simp only [hmo, false_and, ↓reduceIte]
            have hrm : (m - base) % stride ≠ 0 := by
              have h1 : (mirCnt - 1) * stride < m - base := by omega
              have h2 : m - base < (mirCnt - 1) * stride + stride := by omega
              have h3 : (m - base) = (mirCnt - 1) * stride + ((m - base) - (mirCnt - 1) * stride) := by omega
              rw [h3, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega
            simp [hrm]
        · rw [lane_of_lt_pow hr_lt (by omega)]
          simp [show ¬ m ≤ mOff by omega]
    have hno_carry : ∀ m, lane Wc (scatterTreeAux Ws Wc stride cShift 20 n x <<< (mOff * Wc)) m +
        lane Wc (rev <<< (base * Wc)) m < 2 ^ Wc := by
      intro m
      rw [hfwd_lane m, hrev_lane m]
      split_ifs with h1 h2
      · have hm0 : m = mOff := by omega
        subst hm0; simp only [Nat.sub_self, Nat.zero_div]
        have := hx 0 (by omega); omega
      · have := hx ((m - mOff) / stride) h1.2.2; omega
      · have := hx ((mOff - m) / stride) (by omega); omega
      · positivity
    constructor
    · have hsum_lt : ∀ L A B, A < 2 ^ (L * Wc) → B < 2 ^ (L * Wc) →
          (∀ m, lane Wc A m + lane Wc B m < 2 ^ Wc) → A + B < 2 ^ (L * Wc) := by
        intro L A B hA hB hnc
        rw [eq_sum_lanes Wc L A hA, eq_sum_lanes Wc L B hB, ← Finset.sum_add_distrib]
        simp_rw [← add_mul]
        exact sum_lanes_lt Wc _ L (fun m _ => hnc m)
      exact hsum_lt (mOff + n * stride) _ _ hfwd_lt hrev_lt hno_carry
    · intro m hm
      rw [lane_add_eq hW0 hno_carry m, hfwd_lane m, hrev_lane m]
      have hd : mOff ≤ m → (m - mOff) / stride < n := fun h => (Nat.div_lt_iff_lt_mul hst).mpr (by omega)
      by_cases h1 : mOff ≤ m
      · simp [h1, hd h1, hmc_pos]
      · simp [h1, hmc_pos]

theorem complex_mul_conv_re {Wc B nA nB shift arp arm aip aim brp brm bip bim : Nat}
    (hW : 0 < Wc)
    (harp : arp < 2 ^ (nA * Wc)) (hbarp : ∀ k < nA, lane Wc arp k < 2 ^ B)
    (harm : arm < 2 ^ (nA * Wc)) (hbarm : ∀ k < nA, lane Wc arm k < 2 ^ B)
    (haip : aip < 2 ^ (nA * Wc)) (hbaip : ∀ k < nA, lane Wc aip k < 2 ^ B)
    (haim : aim < 2 ^ (nA * Wc)) (hbaim : ∀ k < nA, lane Wc aim k < 2 ^ B)
    (hbrp : brp < 2 ^ (nB * Wc)) (hbbrp : ∀ m < nB, lane Wc brp m < 2 ^ B)
    (hbrm : brm < 2 ^ (nB * Wc)) (hbbrm : ∀ m < nB, lane Wc brm m < 2 ^ B)
    (hbip : bip < 2 ^ (nB * Wc)) (hbbip : ∀ m < nB, lane Wc bip m < 2 ^ B)
    (hbim : bim < 2 ^ (nB * Wc)) (hbbim : ∀ m < nB, lane Wc bim m < 2 ^ B)
    (hfit : 4 * (nA * (2 ^ B * 2 ^ B)) < 2 ^ Wc) (j : Nat) :
    laneInt Wc ((arp * brp + arm * brm + aip * bim + aim * bip) >>> (shift * Wc))
               ((arp * brm + arm * brp + aip * bip + aim * bim) >>> (shift * Wc)) j =
      ∑ k ∈ range nA, ∑ m ∈ range nB,
        if k + m = shift + j then
          laneInt Wc arp arm k * laneInt Wc brp brm m - laneInt Wc aip aim k * laneInt Wc bip bim m
        else 0 := by
  have hf1 : nA * (2 ^ B * 2 ^ B) < 2 ^ Wc := by omega
  have b1 := lane_mul_le harp hbarp hbrp hbbrp hf1
  have b2 := lane_mul_le harm hbarm hbrm hbbrm hf1
  have b3 := lane_mul_le haip hbaip hbim hbbim hf1
  have b4 := lane_mul_le haim hbaim hbip hbbip hf1
  have b5 := lane_mul_le harp hbarp hbrm hbbrm hf1
  have b6 := lane_mul_le harm hbarm hbrp hbbrp hf1
  have b7 := lane_mul_le haip hbaip hbip hbbip hf1
  have b8 := lane_mul_le haim hbaim hbim hbbim hf1
  have hL : ∀ u1 u2 u3 u4, (∀ n, lane Wc u1 n ≤ nA * (2 ^ B * 2 ^ B)) →
      (∀ n, lane Wc u2 n ≤ nA * (2 ^ B * 2 ^ B)) → (∀ n, lane Wc u3 n ≤ nA * (2 ^ B * 2 ^ B)) →
      (∀ n, lane Wc u4 n ≤ nA * (2 ^ B * 2 ^ B)) →
      ∀ n, lane Wc (u1 + u2 + u3 + u4) n = lane Wc u1 n + lane Wc u2 n + lane Wc u3 n + lane Wc u4 n := by
    intro u1 u2 u3 u4 h1 h2 h3 h4 n
    have a12 := lane_add_eq hW (U := u1) (V := u2) (fun m => by have := h1 m; have := h2 m; omega)
    have a123 := lane_add_eq hW (U := u1 + u2) (V := u3) (fun m => by rw [a12]; have := h1 m; have := h2 m; have := h3 m; omega)
    have a1234 := lane_add_eq hW (U := u1 + u2 + u3) (V := u4) (fun m => by rw [a123, a12]; have := h1 m; have := h2 m; have := h3 m; have := h4 m; omega)
    rw [a1234, a123, a12]
  rw [laneInt_shiftRight_mul, laneInt, hL _ _ _ _ b1 b2 b3 b4, hL _ _ _ _ b5 b6 b7 b8,
      lane_mul_conv harp hbarp hbrp hbbrp hf1, lane_mul_conv harm hbarm hbrm hbbrm hf1,
      lane_mul_conv haip hbaip hbim hbbim hf1, lane_mul_conv haim hbaim hbip hbbip hf1,
      lane_mul_conv harp hbarp hbrm hbbrm hf1, lane_mul_conv harm hbarm hbrp hbbrp hf1,
      lane_mul_conv haip hbaip hbip hbbip hf1, lane_mul_conv haim hbaim hbim hbbim hf1]
  push_cast; simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_
  unfold laneInt; split_ifs <;> ring

theorem complex_mul_conv_im {Wc B nA nB shift arp arm aip aim brp brm bip bim : Nat}
    (hW : 0 < Wc)
    (harp : arp < 2 ^ (nA * Wc)) (hbarp : ∀ k < nA, lane Wc arp k < 2 ^ B)
    (harm : arm < 2 ^ (nA * Wc)) (hbarm : ∀ k < nA, lane Wc arm k < 2 ^ B)
    (haip : aip < 2 ^ (nA * Wc)) (hbaip : ∀ k < nA, lane Wc aip k < 2 ^ B)
    (haim : aim < 2 ^ (nA * Wc)) (hbaim : ∀ k < nA, lane Wc aim k < 2 ^ B)
    (hbrp : brp < 2 ^ (nB * Wc)) (hbbrp : ∀ m < nB, lane Wc brp m < 2 ^ B)
    (hbrm : brm < 2 ^ (nB * Wc)) (hbbrm : ∀ m < nB, lane Wc brm m < 2 ^ B)
    (hbip : bip < 2 ^ (nB * Wc)) (hbbip : ∀ m < nB, lane Wc bip m < 2 ^ B)
    (hbim : bim < 2 ^ (nB * Wc)) (hbbim : ∀ m < nB, lane Wc bim m < 2 ^ B)
    (hfit : 4 * (nA * (2 ^ B * 2 ^ B)) < 2 ^ Wc) (j : Nat) :
    laneInt Wc ((arp * bip + arm * bim + aip * brp + aim * brm) >>> (shift * Wc))
               ((arp * bim + arm * bip + aip * brm + aim * brp) >>> (shift * Wc)) j =
      ∑ k ∈ range nA, ∑ m ∈ range nB,
        if k + m = shift + j then
          laneInt Wc arp arm k * laneInt Wc bip bim m + laneInt Wc aip aim k * laneInt Wc brp brm m
        else 0 := by
  have h := complex_mul_conv_re (shift := shift) hW harp hbarp harm hbarm haip hbaip haim hbaim
    hbip hbbip hbim hbbim hbrm hbbrm hbrp hbbrp hfit j
  refine h.trans (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_)
  unfold laneInt; split_ifs <;> ring

end SignUnc.Swar
