module


public import SUCert.SwarCore
public import SUCert.IvalCore

@[expose] public section

namespace SignUnc.Swar

open Ival

def sumSignedAux (W mask : Nat) : Nat → Nat → Nat → Int → Int
  | 0, _, _, acc => acc
  | n + 1, xp, xm, acc =>
    let v : Int := ((xp &&& mask : Nat) : Int) - ((xm &&& mask : Nat) : Int)
    sumSignedAux W mask n (xp >>> W) (xm >>> W) (acc + v)

def sumSigned (W n xp xm : Nat) : Int :=
  sumSignedAux W (laneMask W) n xp xm 0

def dotStrideAux (W mask stepShift : Nat) : Nat → Nat → Nat → Nat → Int → Int
  | 0, _, _, _, acc => acc
  | n + 1, cp, cm, phi, acc =>
    let c : Int := ((cp &&& mask : Nat) : Int) - ((cm &&& mask : Nat) : Int)
    let p : Int := ((phi &&& mask : Nat) : Int)
    dotStrideAux W mask stepShift n (cp >>> W) (cm >>> W) (phi >>> stepShift) (acc + c * p)

def dotStride (W stride n cp cm phi : Nat) : Int :=
  dotStrideAux W (laneMask W) (stride * W) n cp cm phi 0

def ballNear64 (m : Int) (r : Nat) (ob : Option Ball) : Bool :=
  match ob with
  | none => false
  | some v =>
    let diff := (v.m - m * ((1 <<< 16 : Nat) : Int)).natAbs
    decide (diff + v.r ≤ r * (1 <<< 16))

def ballLe64 (hi : Int) (ob : Option Ball) : Bool :=
  match ob with
  | none => false
  | some v => decide (v.m + (v.r : Int) ≤ hi * ((1 <<< 16 : Nat) : Int))

def ballGe64 (lo : Int) (ob : Option Ball) : Bool :=
  match ob with
  | none => false
  | some v => decide (lo * ((1 <<< 16 : Nat) : Int) ≤ v.m - (v.r : Int))

def ballLeRat (num : Int) (den : Nat) (ob : Option Ball) : Bool :=
  match ob with
  | none => false
  | some v => decide ((v.m + (v.r : Int)) * (den : Int) ≤ num * ((1 <<< 80 : Nat) : Int))

end SignUnc.Swar
