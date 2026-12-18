module


public import SUCert.SwarEval

@[expose] public section

namespace SignUnc.Swar

@[inline] def sliceL (W off n X : Nat) : Nat :=
  (X >>> (off * W)) &&& laneMask (n * W)

def widenTreeAux (Wa Wb : Nat) : Nat → Nat → Nat → Nat
  | _, 0, _ => 0
  | 0, _, X => X &&& laneMask Wa
  | fuel + 1, n, X =>
    if n == 1 then X &&& laneMask Wa
    else
      let h := n >>> 1
      let lo := widenTreeAux Wa Wb fuel h (X &&& laneMask (h * Wa))
      let hi := widenTreeAux Wa Wb fuel (n - h) (X >>> (h * Wa))
      lo + (hi <<< (h * Wb))

@[inline] def widenTree (Wa Wb n X : Nat) : Nat :=
  widenTreeAux Wa Wb 20 n X

def revWidenTreeAux (Wa Wb : Nat) : Nat → Nat → Nat → Nat
  | _, 0, _ => 0
  | 0, _, X => X &&& laneMask Wa
  | fuel + 1, n, X =>
    if n == 1 then X &&& laneMask Wa
    else
      let h := n >>> 1
      let lo := revWidenTreeAux Wa Wb fuel h (X &&& laneMask (h * Wa))
      let hi := revWidenTreeAux Wa Wb fuel (n - h) (X >>> (h * Wa))
      hi + (lo <<< ((n - h) * Wb))

@[inline] def revWidenTree (Wa Wb n X : Nat) : Nat :=
  revWidenTreeAux Wa Wb 20 n X

def scatterTreeAux (Ws Wc stride cShift : Nat) : Nat → Nat → Nat → Nat
  | _, 0, _ => 0
  | 0, _, X => (X &&& laneMask Ws) <<< cShift
  | fuel + 1, n, X =>
    if n == 1 then (X &&& laneMask Ws) <<< cShift
    else
      let h := n >>> 1
      let lo := scatterTreeAux Ws Wc stride cShift fuel h (X &&& laneMask (h * Ws))
      let hi := scatterTreeAux Ws Wc stride cShift fuel (n - h) (X >>> (h * Ws))
      lo + (hi <<< (h * stride * Wc))

@[inline] def scatterTree (Ws Wc stride cShift n X : Nat) : Nat :=
  scatterTreeAux Ws Wc stride cShift 20 n X

def chirpKerFast (Ws Wc shift lenOut x : Nat) : Nat :=
  let left := revWidenTree Ws Wc (shift + 1) x
  let right := widenTree Ws Wc (lenOut - 1) (x >>> Ws)
  left + (right <<< ((shift + 1) * Wc))

def mirrorKerFast (Ws Wc D : Nat) (odd : Bool) (kp km : Nat) : Nat × Nat :=
  let posP := widenTree Ws Wc (D + 1) kp
  let posM := widenTree Ws Wc (D + 1) km
  let negP := revWidenTree Ws Wc D (if odd then km >>> Ws else kp >>> Ws)
  let negM := revWidenTree Ws Wc D (if odd then kp >>> Ws else km >>> Ws)
  (negP + (posP <<< (D * Wc)), negM + (posM <<< (D * Wc)))

def scatterSymFast (Ws Wc stride mOff cShift mirCnt n x : Nat) : Nat :=
  let fwd := scatterTree Ws Wc stride cShift n x <<< (mOff * Wc)
  if mirCnt == 0 then fwd
  else
    let rev := scatterTree Ws Wc stride cShift mirCnt (revWidenTree Ws Ws mirCnt x)
    let base := mOff - (mirCnt - 1) * stride
    fwd + (rev <<< (base * Wc))


def checkShiftChk (cs Wa Wz ma mz P tol : Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, rem, _, _, _, _ => rem == 0
  | c + 1, off, rem, ap, am, zp, zm =>
    if rem == 0 then true
    else
      let k := min cs rem
      checkShiftW Wa Wz ma mz P tol k
        (sliceL Wa off k ap) (sliceL Wa off k am)
        (sliceL Wz off k zp) (sliceL Wz off k zm) &&
      checkShiftChk cs Wa Wz ma mz P tol c (off + k) (rem - k) ap am zp zm

def checkReCMulChk (cs Wa Wb Wz ma mb mz P tol : Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, rem, _, _, _, _, _, _, _, _, _, _ => rem == 0
  | c + 1, off, rem, arp, arm, aip, aim, brp, brm, bip, bim, zrp, zrm =>
    if rem == 0 then true
    else
      let k := min cs rem
      checkReCMulStreamW Wa Wb Wz ma mb mz P tol k
        (sliceL Wa off k arp) (sliceL Wa off k arm) (sliceL Wa off k aip) (sliceL Wa off k aim)
        (sliceL Wb off k brp) (sliceL Wb off k brm) (sliceL Wb off k bip) (sliceL Wb off k bim)
        (sliceL Wz off k zrp) (sliceL Wz off k zrm) &&
      checkReCMulChk cs Wa Wb Wz ma mb mz P tol c (off + k) (rem - k)
        arp arm aip aim brp brm bip bim zrp zrm

def checkMulChk (cs Wa Wb Wz ma mb mz P tol : Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, rem, _, _, _, _, _, _ => rem == 0
  | c + 1, off, rem, ap, am, bp, bm, zp, zm =>
    if rem == 0 then true
    else
      let k := min cs rem
      checkMulStreamW Wa Wb Wz ma mb mz P tol k
        (sliceL Wa off k ap) (sliceL Wa off k am)
        (sliceL Wb off k bp) (sliceL Wb off k bm)
        (sliceL Wz off k zp) (sliceL Wz off k zm) &&
      checkMulChk cs Wa Wb Wz ma mb mz P tol c (off + k) (rem - k) ap am bp bm zp zm

def checkCMulChk (cs Wa Wb Wz ma mb mz P tol : Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, rem, _, _, _, _, _, _, _, _, _, _, _, _ => rem == 0
  | c + 1, off, rem, arp, arm, aip, aim, brp, brm, bip, bim, zrp, zrm, zip_, zim =>
    if rem == 0 then true
    else
      let k := min cs rem
      checkCMulStreamW Wa Wb Wz ma mb mz P tol k
        (sliceL Wa off k arp) (sliceL Wa off k arm) (sliceL Wa off k aip) (sliceL Wa off k aim)
        (sliceL Wb off k brp) (sliceL Wb off k brm) (sliceL Wb off k bip) (sliceL Wb off k bim)
        (sliceL Wz off k zrp) (sliceL Wz off k zrm) (sliceL Wz off k zip_) (sliceL Wz off k zim) &&
      checkCMulChk cs Wa Wb Wz ma mb mz P tol c (off + k) (rem - k)
        arp arm aip aim brp brm bip bim zrp zrm zip_ zim

def checkScaleConstChk (cs Wa Wz ma mz cp cm P tol : Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, rem, _, _, _, _ => rem == 0
  | c + 1, off, rem, ap, am, zp, zm =>
    if rem == 0 then true
    else
      let k := min cs rem
      checkScaleConstW Wa Wz ma mz cp cm P tol k
        (sliceL Wa off k ap) (sliceL Wa off k am)
        (sliceL Wz off k zp) (sliceL Wz off k zm) &&
      checkScaleConstChk cs Wa Wz ma mz cp cm P tol c (off + k) (rem - k) ap am zp zm

def checkCScaleConstChk (cs Wa Wz ma mz crp crm cip cim P tol : Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, rem, _, _, _, _, _, _, _, _ => rem == 0
  | c + 1, off, rem, arp, arm, aip, aim, zrp, zrm, zip_, zim =>
    if rem == 0 then true
    else
      let k := min cs rem
      checkCScaleConstW Wa Wz ma mz crp crm cip cim P tol k
        (sliceL Wa off k arp) (sliceL Wa off k arm) (sliceL Wa off k aip) (sliceL Wa off k aim)
        (sliceL Wz off k zrp) (sliceL Wz off k zrm) (sliceL Wz off k zip_) (sliceL Wz off k zim) &&
      checkCScaleConstChk cs Wa Wz ma mz crp crm cip cim P tol c (off + k) (rem - k)
        arp arm aip aim zrp zrm zip_ zim

def checkEserChk (cs W m P p2 tol alStepP alStepM twoBeP twoBeM : Nat) :
    Nat → Nat → Nat → Int → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, rem, _, _, _, _, _, _, _ => rem == 0
  | c + 1, off, rem, idx0, e0p, e0m, e1p, e1m, e2p, e2m =>
    if rem == 0 then true
    else
      let k := min cs rem
      checkEserStream W m P p2 tol alStepP alStepM twoBeP twoBeM k idx0
        (sliceL W off k e0p) (sliceL W off k e0m)
        (sliceL W off k e1p) (sliceL W off k e1m)
        (sliceL W off k e2p) (sliceL W off k e2m) &&
      checkEserChk cs W m P p2 tol alStepP alStepM twoBeP twoBeM c (off + k) (rem - k)
        (idx0 + k) e0p e0m e1p e1m e2p e2m

end SignUnc.Swar
