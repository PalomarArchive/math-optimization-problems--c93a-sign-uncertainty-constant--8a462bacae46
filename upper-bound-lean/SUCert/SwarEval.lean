module


public import SUCert.SwarCore
public import SUCert.Jet

@[expose] public section

namespace SignUnc.Swar

def checkShiftW (Wa Wz ma mz P tol : Nat) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _ => true
  | n + 1, ap, am, zp, zm =>
    let u := (ap &&& ma) + ((zm &&& mz) <<< P)
    let v := (am &&& ma) + ((zp &&& mz) <<< P)
    let ok := if u ≤ v then decide (v - u ≤ tol) else decide (u - v ≤ tol)
    ok && checkShiftW Wa Wz ma mz P tol n (ap >>> Wa) (am >>> Wa) (zp >>> Wz) (zm >>> Wz)

def sumAbsStream (W m : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | n + 1, ap, am, acc => sumAbsStream W m n (ap >>> W) (am >>> W) (acc + (ap &&& m) + (am &&& m))

def scatterSymAux (Ws Wc ms stride mOff cShift mirMax : Nat) :
    Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | n + 1, idx, x, acc =>
    let v := (x &&& ms) <<< cShift
    let acc1 := acc + (v <<< ((mOff + stride * idx) * Wc))
    let acc2 := if idx ≤ mirMax && stride * idx ≤ mOff then
      acc1 + (v <<< ((mOff - stride * idx) * Wc)) else acc1
    scatterSymAux Ws Wc ms stride mOff cShift mirMax n (idx + 1) (x >>> Ws) acc2

def scatterSym (Ws Wc stride mOff k0 cShift mirMax n x : Nat) : Nat :=
  scatterSymAux Ws Wc (laneMask Ws) stride mOff cShift mirMax n k0 x 0

def mirrorKerAux (Ws Wc ms D : Nat) (odd : Bool) :
    Nat → Nat → Nat → Nat → Nat → Nat → Nat × Nat
  | 0, _, _, _, ap, am => (ap, am)
  | n + 1, d, kp, km, ap, am =>
    let vp := kp &&& ms; let vm := km &&& ms
    let shP := (D + d) * Wc
    let ap1 := ap + (vp <<< shP)
    let am1 := am + (vm <<< shP)
    let (ap2, am2) :=
      if d == 0 then (ap1, am1)
      else
        let shM := (D - d) * Wc
        if odd then (ap1 + (vm <<< shM), am1 + (vp <<< shM))
        else (ap1 + (vp <<< shM), am1 + (vm <<< shM))
    mirrorKerAux Ws Wc ms D odd n (d + 1) (kp >>> Ws) (km >>> Ws) ap2 am2

def mirrorKer (Ws Wc D : Nat) (odd : Bool) (kp km : Nat) : Nat × Nat :=
  mirrorKerAux Ws Wc (laneMask Ws) D odd (D + 1) 0 kp km 0 0

def chirpKerAux (Ws Wc ms shift lenOut : Nat) :
    Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | n + 1, d, x, acc =>
    let v := x &&& ms
    let acc1 := if d < lenOut then acc + (v <<< ((shift + d) * Wc)) else acc
    let acc2 := if 0 < d && d ≤ shift then acc1 + (v <<< ((shift - d) * Wc)) else acc1
    chirpKerAux Ws Wc ms shift lenOut n (d + 1) (x >>> Ws) acc2

def chirpKer (Ws Wc shift lenOut nD x : Nat) : Nat :=
  chirpKerAux Ws Wc (laneMask Ws) shift lenOut nD 0 x 0

def polyCheck : Nat → List Int → Nat → Bool
  | 0, bs, K =>
    match bs with
    | [] => false
    | [b0] => decide ((K : Int) < b0)
    | [b0, b1] => quadNodeOK b0 b1 0 0 K
    | b0 :: b1 :: b2 :: rest => quadNodeOK b0 b1 b2 (rest.map Int.natAbs).sum K
  | fuel + 1, bs, K =>
    polyCheck 0 bs K ||
    let m := bs.length - 1
    let sc := SignUnc.Chk.scaleAux 1 m bs
    let K2 := K * (1 <<< m)
    polyCheck fuel (SignUnc.Chk.tshift (-1) sc) K2 &&
    polyCheck fuel (SignUnc.Chk.tshift 1 sc) K2

def scaleDesc (c : Int) : Nat → List Int → List Int
  | _, [] => []
  | e, b :: bs => b * c ^ e :: scaleDesc c (e - 1) bs

def scaleAsc (c : Int) : Int → List Int → List Int
  | _, [] => []
  | pw, b :: bs => b * pw :: scaleAsc c (pw * c) bs

def polyCheckIcc (fuel : Nat) (lo den : Int) (bs : List Int) (K : Nat) : Bool :=
  if 0 < den ∧ lo ≤ den then
    let m := bs.length - 1
    let d2 := 2 * den
    let q := scaleAsc (den - lo) 1 (SignUnc.Chk.tshift (den + lo) (scaleDesc d2 m bs))
    let Km := K * (d2.natAbs) ^ m
    polyCheck fuel q Km
  else false

@[inline] def headInt (mask p m_ : Nat) : Int :=
  ((p &&& mask : Nat) : Int) - ((m_ &&& mask : Nat) : Int)

def addPolyScaled (e : Int) : List Int → List Int → List Int
  | [], acc => acc
  | _, [] => []
  | t :: ts, a :: as => (a + e * t) :: addPolyScaled e ts as

def addPolyProd : List Int → List Int → List Int → List Int
  | [], _, acc => acc
  | _, _, [] => []
  | e :: es, ts, a :: as =>
    match addPolyScaled e ts (a :: as) with
    | [] => []
    | a' :: as' => a' :: addPolyProd es ts as'

def addPolyProdList : List (List Int × List Int) → List Int → List Int
  | [], acc => acc
  | (es, ts) :: rest, acc => addPolyProdList rest (addPolyProd es ts acc)

def checkZoneShard (W mask K fuel : Nat) :
    Nat → List (Nat × Nat) → Nat → List (List (Nat × Nat) × List (Nat × Nat)) → Bool
  | 0, _, _, _ => true
  | n + 1, bs, tf, fs =>
    let b0 := (bs.map fun pm => headInt mask pm.1 pm.2)
    let tf0 : Int := ((tf &&& mask : Nat) : Int)
    let init : List Int :=
      match b0 with
      | [] => []
      | c0 :: cs => ((c0 + tf0) * (2 ^ 64 : Nat)) :: cs.map (· * (2 ^ 64 : Nat))
    let fvals := fs.map fun f =>
      (f.1.map fun pm => headInt mask pm.1 pm.2, f.2.map fun pm => headInt mask pm.1 pm.2)
    let gpoly := addPolyProdList fvals init
    polyCheck fuel gpoly K &&
    checkZoneShard W mask K fuel n
      (bs.map fun pm => (pm.1 >>> W, pm.2 >>> W))
      (tf >>> W)
      (fs.map fun (es, ts) =>
        (es.map fun pm => (pm.1 >>> W, pm.2 >>> W), ts.map fun pm => (pm.1 >>> W, pm.2 >>> W)))

def shiftBs (s : Nat) (bs : List (Nat × Nat)) : List (Nat × Nat) :=
  bs.map fun pm => (pm.1 >>> s, pm.2 >>> s)

def shiftFs (s : Nat) (fs : List (List (Nat × Nat) × List (Nat × Nat))) :
    List (List (Nat × Nat) × List (Nat × Nat)) :=
  fs.map fun f => (shiftBs s f.1, shiftBs s f.2)

private theorem shiftBs_zero : ∀ bs : List (Nat × Nat), shiftBs 0 bs = bs
  | [] => rfl
  | (x, y) :: xs => by
    show (x >>> 0, y >>> 0) :: shiftBs 0 xs = (x, y) :: xs
    rw [Nat.shiftRight_zero, Nat.shiftRight_zero, shiftBs_zero xs]

private theorem shiftFs_zero : ∀ fs : List (List (Nat × Nat) × List (Nat × Nat)), shiftFs 0 fs = fs
  | [] => rfl
  | (es, ts) :: xs => by
    show (shiftBs 0 es, shiftBs 0 ts) :: shiftFs 0 xs = (es, ts) :: xs
    rw [shiftBs_zero es, shiftBs_zero ts, shiftFs_zero xs]

private theorem shiftBs_shiftBs (a b : Nat) : ∀ bs : List (Nat × Nat),
    shiftBs b (shiftBs a bs) = shiftBs (a + b) bs
  | [] => rfl
  | (x, y) :: xs => by
    show (x >>> a >>> b, y >>> a >>> b) :: shiftBs b (shiftBs a xs) = (x >>> (a + b), y >>> (a + b)) :: shiftBs (a + b) xs
    rw [← Nat.shiftRight_add, ← Nat.shiftRight_add, shiftBs_shiftBs a b xs]

private theorem shiftFs_shiftFs (a b : Nat) : ∀ fs : List (List (Nat × Nat) × List (Nat × Nat)),
    shiftFs b (shiftFs a fs) = shiftFs (a + b) fs
  | [] => rfl
  | (es, ts) :: xs => by
    show (shiftBs b (shiftBs a es), shiftBs b (shiftBs a ts)) :: shiftFs b (shiftFs a xs) =
      (shiftBs (a + b) es, shiftBs (a + b) ts) :: shiftFs (a + b) xs
    rw [shiftBs_shiftBs a b es, shiftBs_shiftBs a b ts, shiftFs_shiftFs a b xs]

theorem checkZoneShard_add (W mask K fuel : Nat) :
    ∀ (n1 n2 : Nat) bs tf fs,
      checkZoneShard W mask K fuel n1 bs tf fs = true →
      checkZoneShard W mask K fuel n2 (shiftBs (n1 * W) bs) (tf >>> (n1 * W)) (shiftFs (n1 * W) fs) = true →
      checkZoneShard W mask K fuel (n1 + n2) bs tf fs = true
  | 0, _, _, _, _, _, h2 => by
    rw [Nat.zero_add]
    rw [Nat.zero_mul, shiftBs_zero, shiftFs_zero, Nat.shiftRight_zero] at h2
    exact h2
  | n1 + 1, n2, bs, tf, fs, h1, h2 => by
    rw [Nat.succ_add]
    simp only [checkZoneShard, Bool.and_eq_true] at h1 ⊢
    refine ⟨h1.1, ?_⟩
    apply checkZoneShard_add W mask K fuel n1 n2 _ _ _ h1.2
    have hm : W + n1 * W = (n1 + 1) * W := by rw [Nat.succ_mul, Nat.add_comm]
    change checkZoneShard W mask K fuel n2
      (shiftBs (n1 * W) (shiftBs W bs)) ((tf >>> W) >>> (n1 * W)) (shiftFs (n1 * W) (shiftFs W fs)) = true
    rw [shiftBs_shiftBs, shiftFs_shiftFs, ← Nat.shiftRight_add, hm]
    exact h2

theorem checkZoneShard_add_from (W mask K fuel off n1 n2 : Nat) bs tf fs
    (h1 : checkZoneShard W mask K fuel n1 (shiftBs (off * W) bs) (tf >>> (off * W)) (shiftFs (off * W) fs) = true)
    (h2 : checkZoneShard W mask K fuel n2 (shiftBs ((off + n1) * W) bs) (tf >>> ((off + n1) * W)) (shiftFs ((off + n1) * W) fs) = true) :
    checkZoneShard W mask K fuel (n1 + n2) (shiftBs (off * W) bs) (tf >>> (off * W)) (shiftFs (off * W) fs) = true := by
  apply checkZoneShard_add W mask K fuel n1 n2 _ _ _ h1
  rw [shiftBs_shiftBs, shiftFs_shiftFs, ← Nat.shiftRight_add, ← Nat.add_mul]
  exact h2

theorem checkZoneShard_of_from0 (W mask K fuel n : Nat) bs tf fs
    (h : checkZoneShard W mask K fuel n (shiftBs (0 * W) bs) (tf >>> (0 * W)) (shiftFs (0 * W) fs) = true) :
    checkZoneShard W mask K fuel n bs tf fs = true := by
  rw [Nat.zero_mul, shiftBs_zero, shiftFs_zero, Nat.shiftRight_zero] at h
  exact h

end SignUnc.Swar
