module


@[expose] public section

namespace SignUnc.Swar

@[inline] def laneMask (W : Nat) : Nat := (1 <<< W) - 1

@[inline] def lane (W X n : Nat) : Nat := (X >>> (n * W)) &&& laneMask W

def repLane (W pat : Nat) : Nat → Nat
  | 0 => pat
  | k + 1 =>
    let h := repLane W pat k
    h ||| (h <<< (W * (1 <<< k)))

def repLaneAux (W : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _ => 0
  | _, 0, _, _ => 0
  | fuel + 1, n, blk, stride =>
    let rest := repLaneAux W fuel (n >>> 1) (blk ||| (blk <<< (W * stride))) (stride <<< 1)
    if n &&& 1 == 1 then blk ||| (rest <<< (W * stride)) else rest

def repPat (W pat n : Nat) : Nat := repLaneAux W 64 n pat 1

def checkBound (W B n X : Nat) : Bool :=
  let hiPat := (1 <<< W) - (1 <<< B)
  decide (B ≤ W) && ((X >>> (n * W)) == 0) && ((X &&& repPat W hiPat n) == 0)

def convEqCheck (W shift lenOut ap am bp bm zp zm : Nat) : Bool :=
  let winMask := (1 <<< (lenOut * W)) - 1
  let lhs := (((ap * bp + am * bm) >>> (shift * W)) &&& winMask) + zm
  let rhs := (((ap * bm + am * bp) >>> (shift * W)) &&& winMask) + zp
  lhs == rhs

@[inline] def signedDiffLe (ap am bp bm tol : Nat) : Bool :=
  let u := ap + bm
  let v := am + bp
  if u ≤ v then decide (v - u ≤ tol) else decide (u - v ≤ tol)

@[inline] def laneMulNear (P ap am bp bm zp zm tol : Nat) : Bool :=
  let u := ap * bp + am * bm + (zm <<< P)
  let v := ap * bm + am * bp + (zp <<< P)
  if u ≤ v then decide (v - u ≤ tol) else decide (u - v ≤ tol)

def checkMulStream (W P tol : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _, _, _ => true
  | n + 1, ap, am, bp, bm, zp, zm =>
    let m := laneMask W
    laneMulNear P (ap &&& m) (am &&& m) (bp &&& m) (bm &&& m) (zp &&& m) (zm &&& m) tol &&
    checkMulStream W P tol n (ap >>> W) (am >>> W) (bp >>> W) (bm >>> W) (zp >>> W) (zm >>> W)

def checkCMulStream (W P tol : Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _, _, _, _, _, _, _, _, _ => true
  | n + 1, arp, arm, aip, aim, brp, brm, bip, bim, zrp, zrm, zip_, zim =>
    let m := laneMask W
    let xr0 := arp &&& m; let xr1 := arm &&& m; let xi0 := aip &&& m; let xi1 := aim &&& m
    let yr0 := brp &&& m; let yr1 := brm &&& m; let yi0 := bip &&& m; let yi1 := bim &&& m
    let zr0 := zrp &&& m; let zr1 := zrm &&& m; let zi0 := zip_ &&& m; let zi1 := zim &&& m
    let rp := xr0 * yr0 + xr1 * yr1 + xi0 * yi1 + xi1 * yi0 + (zr1 <<< P)
    let rm := xr0 * yr1 + xr1 * yr0 + xi0 * yi0 + xi1 * yi1 + (zr0 <<< P)
    let okR := if rp ≤ rm then decide (rm - rp ≤ tol) else decide (rp - rm ≤ tol)
    let ip := xr0 * yi0 + xr1 * yi1 + xi0 * yr0 + xi1 * yr1 + (zi1 <<< P)
    let im := xr0 * yi1 + xr1 * yi0 + xi0 * yr1 + xi1 * yr0 + (zi0 <<< P)
    let okI := if ip ≤ im then decide (im - ip ≤ tol) else decide (ip - im ≤ tol)
    okR && okI &&
    checkCMulStream W P tol n
      (arp >>> W) (arm >>> W) (aip >>> W) (aim >>> W)
      (brp >>> W) (brm >>> W) (bip >>> W) (bim >>> W)
      (zrp >>> W) (zrm >>> W) (zip_ >>> W) (zim >>> W)

def quadNodeOK (b0 b1 b2 : Int) (r3 K : Nat) : Bool :=
  let r1 := b1.natAbs + b2.natAbs + r3 + K
  if (r1 : Int) < b0 then true
  else
    let a2 : Int := b2 - (r3 : Int)
    let a0 : Int := b0 - ((r3 + K : Nat) : Int)
    decide (0 < a2) && decide (0 < a0) && decide (b1 * b1 < 4 * a2 * a0)

@[inline] def laneInt (W Xp Xm n : Nat) : Int := (lane W Xp n : Int) - (lane W Xm n : Int)

def checkMulStreamW (Wa Wb Wz ma mb mz P tol : Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _, _, _ => true
  | n + 1, ap, am, bp, bm, zp, zm =>
    laneMulNear P (ap &&& ma) (am &&& ma) (bp &&& mb) (bm &&& mb) (zp &&& mz) (zm &&& mz) tol &&
    checkMulStreamW Wa Wb Wz ma mb mz P tol n
      (ap >>> Wa) (am >>> Wa) (bp >>> Wb) (bm >>> Wb) (zp >>> Wz) (zm >>> Wz)

def checkCMulStreamW (Wa Wb Wz ma mb mz P tol : Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _, _, _, _, _, _, _, _, _ => true
  | n + 1, arp, arm, aip, aim, brp, brm, bip, bim, zrp, zrm, zip_, zim =>
    let xr0 := arp &&& ma; let xr1 := arm &&& ma; let xi0 := aip &&& ma; let xi1 := aim &&& ma
    let yr0 := brp &&& mb; let yr1 := brm &&& mb; let yi0 := bip &&& mb; let yi1 := bim &&& mb
    let zr0 := zrp &&& mz; let zr1 := zrm &&& mz; let zi0 := zip_ &&& mz; let zi1 := zim &&& mz
    let rp := xr0 * yr0 + xr1 * yr1 + xi0 * yi1 + xi1 * yi0 + (zr1 <<< P)
    let rm := xr0 * yr1 + xr1 * yr0 + xi0 * yi0 + xi1 * yi1 + (zr0 <<< P)
    let okR := if rp ≤ rm then decide (rm - rp ≤ tol) else decide (rp - rm ≤ tol)
    let ip := xr0 * yi0 + xr1 * yi1 + xi0 * yr0 + xi1 * yr1 + (zi1 <<< P)
    let im := xr0 * yi1 + xr1 * yi0 + xi0 * yr1 + xi1 * yr0 + (zi0 <<< P)
    let okI := if ip ≤ im then decide (im - ip ≤ tol) else decide (ip - im ≤ tol)
    okR && okI &&
    checkCMulStreamW Wa Wb Wz ma mb mz P tol n
      (arp >>> Wa) (arm >>> Wa) (aip >>> Wa) (aim >>> Wa)
      (brp >>> Wb) (brm >>> Wb) (bip >>> Wb) (bim >>> Wb)
      (zrp >>> Wz) (zrm >>> Wz) (zip_ >>> Wz) (zim >>> Wz)

def checkReCMulStreamW (Wa Wb Wz ma mb mz P tol : Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _, _, _, _, _, _, _ => true
  | n + 1, arp, arm, aip, aim, brp, brm, bip, bim, zrp, zrm =>
    let xr0 := arp &&& ma; let xr1 := arm &&& ma; let xi0 := aip &&& ma; let xi1 := aim &&& ma
    let yr0 := brp &&& mb; let yr1 := brm &&& mb; let yi0 := bip &&& mb; let yi1 := bim &&& mb
    let zr0 := zrp &&& mz; let zr1 := zrm &&& mz
    let rp := xr0 * yr0 + xr1 * yr1 + xi0 * yi1 + xi1 * yi0 + (zr1 <<< P)
    let rm := xr0 * yr1 + xr1 * yr0 + xi0 * yi0 + xi1 * yi1 + (zr0 <<< P)
    let okR := if rp ≤ rm then decide (rm - rp ≤ tol) else decide (rp - rm ≤ tol)
    okR &&
    checkReCMulStreamW Wa Wb Wz ma mb mz P tol n
      (arp >>> Wa) (arm >>> Wa) (aip >>> Wa) (aim >>> Wa)
      (brp >>> Wb) (brm >>> Wb) (bip >>> Wb) (bim >>> Wb)
      (zrp >>> Wz) (zrm >>> Wz)

def checkScaleConstW (Wa Wz ma mz cp cm P tol : Nat) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _ => true
  | n + 1, ap, am, zp, zm =>
    laneMulNear P (ap &&& ma) (am &&& ma) cp cm (zp &&& mz) (zm &&& mz) tol &&
    checkScaleConstW Wa Wz ma mz cp cm P tol n (ap >>> Wa) (am >>> Wa) (zp >>> Wz) (zm >>> Wz)

def checkCScaleConstW (Wa Wz ma mz crp crm cip cim P tol : Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _, _, _, _, _ => true
  | n + 1, arp, arm, aip, aim, zrp, zrm, zip_, zim =>
    let xr0 := arp &&& ma; let xr1 := arm &&& ma; let xi0 := aip &&& ma; let xi1 := aim &&& ma
    let zr0 := zrp &&& mz; let zr1 := zrm &&& mz; let zi0 := zip_ &&& mz; let zi1 := zim &&& mz
    let rp := xr0 * crp + xr1 * crm + xi0 * cim + xi1 * cip + (zr1 <<< P)
    let rm := xr0 * crm + xr1 * crp + xi0 * cip + xi1 * cim + (zr0 <<< P)
    let okR := if rp ≤ rm then decide (rm - rp ≤ tol) else decide (rp - rm ≤ tol)
    let ip := xr0 * cip + xr1 * cim + xi0 * crp + xi1 * crm + (zi1 <<< P)
    let im := xr0 * cim + xr1 * cip + xi0 * crm + xi1 * crp + (zi0 <<< P)
    let okI := if ip ≤ im then decide (im - ip ≤ tol) else decide (ip - im ≤ tol)
    okR && okI &&
    checkCScaleConstW Wa Wz ma mz crp crm cip cim P tol n
      (arp >>> Wa) (arm >>> Wa) (aip >>> Wa) (aim >>> Wa)
      (zrp >>> Wz) (zrm >>> Wz) (zip_ >>> Wz) (zim >>> Wz)

def checkMulIdxW (Wa Wz ma mz : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _, _ => true
  | n + 1, k, ap, am, zp, zm =>
    (((ap &&& ma) * k == (zp &&& mz)) && ((am &&& ma) * k == (zm &&& mz))) &&
    checkMulIdxW Wa Wz ma mz n (k + 1) (ap >>> Wa) (am >>> Wa) (zp >>> Wz) (zm >>> Wz)

def checkWiden (Wa Wb ma mb : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | n + 1, x, y => ((x &&& ma) == (y &&& mb)) && checkWiden Wa Wb ma mb n (x >>> Wa) (y >>> Wb)

def scatterAux (W stride : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | n + 1, shift, x, acc =>
    let m := laneMask 72
    scatterAux W stride n (shift + stride * W) (x >>> 72) (acc + ((x &&& m) <<< shift))

def checkEserStream (W m P p2 tol : Nat) (alStepP alStepM twoBeP twoBeM : Nat) :
    Nat → Int → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _, _, _, _ => true
  | n + 1, idx, e0p, e0m, e1p, e1m, e2p, e2m =>
    let u0p := e0p &&& m; let u0m := e0m &&& m
    let u1p := e1p &&& m; let u1m := e1m &&& m
    let u2p := e2p &&& m; let u2m := e2m &&& m
    let k := idx.natAbs
    let (ap, am) := if 0 ≤ idx then (alStepP * k, alStepM * k) else (alStepM * k, alStepP * k)
    let lp := ap * u1p + am * u1m + twoBeP * u0p + twoBeM * u0m + ((p2 * u2m) <<< P)
    let lm := ap * u1m + am * u1p + twoBeP * u0m + twoBeM * u0p + ((p2 * u2p) <<< P)
    let ok := if lp ≤ lm then decide (lm - lp ≤ tol) else decide (lp - lm ≤ tol)
    ok && checkEserStream W m P p2 tol alStepP alStepM twoBeP twoBeM n (idx + 1)
      (e0p >>> W) (e0m >>> W) (e1p >>> W) (e1m >>> W) (e2p >>> W) (e2m >>> W)

end SignUnc.Swar
