module

/-
Adapted from Tejasvi Singh Tomar's `sign-uncertainty-constant` (v6, Apache License, Version 2.0).
Modified by G. Du, 2026, for Lean 4.36.0 and new certificate parameters; see NOTICE.
-/

public import SUCert.IvalCore

@[expose] public section


namespace SignUnc.Chk

open Ival Ival.Ball

structure GT where
  an : Nat
  ad : Nat
  sn : Int
  sd : Nat
  cn : Int
  cd : Nat
deriving Repr, Inhabited

structure PT where
  A : Ball
  S : Ball
  C : Ball
  Ai : Ball
  Q : Ball
deriving Repr, Inhabited

def isqrtAux (N : Nat) : Nat → Nat → Nat
  | 0, x => x
  | fuel + 1, x =>
    let y := (x + N / x) / 2
    if y < x then isqrtAux N fuel y else x

def isqrt (N : Nat) : Nat := if N = 0 then 0 else isqrtAux N 400 (2 ^ (Nat.log2 N / 2 + 1))

def twoOverSqrt (P an ad : Nat) : Option Ball :=
  let N := 4 * ad * 2 ^ (2 * P) / an
  let m := isqrt N
  if 0 < an ∧ m * m ≤ N ∧ N < (m + 1) * (m + 1) then some ⟨m, 1⟩ else none

def prep (P : Nat) (t : GT) : Option PT :=
  if 0 < t.an ∧ 0 < t.ad ∧ 0 < t.sd ∧ 0 < t.cd then
    match twoOverSqrt P t.an t.ad with
    | some Q => some ⟨ofRat P t.an t.ad, ofRat P t.sn t.sd, ofRat P t.cn t.cd, ofRat P t.ad t.an, Q⟩
    | none => none
  else none

def prepAll (P : Nat) : List GT → Option (List PT)
  | [] => some []
  | t :: L =>
    match prep P t, prepAll P L with
    | some p, some ps => some (p :: ps)
    | _, _ => none

def term01 (P n k : Nat) (t : PT) (Y : Ball) : Option (Ball × Ball) :=
  (expB' P n (neg (mul P (mul P (piB P) t.A) (mul P (sub Y t.S) (sub Y t.S))))).bind fun E1 =>
  (expB' P n (neg (mul P (mul P (piB P) t.A) (mul P (add Y t.S) (add Y t.S))))).bind fun E2 =>
  (expB' P n (neg (mul P (piB P) (mul P (mul P Y Y) t.Ai)))).bind fun H =>
  (cosSinTurn P n k (mul P t.S Y)).bind fun cs =>
    let PI := piB P
    let d1 := sub Y t.S
    let d2 := add Y t.S
    let pa := mul P PI t.A
    let QH := mul P t.Q H
    let v0 := add (add E1 E2) (mul P QH cs.1)
    let gb1 := neg (mul P (mulInt 2 pa) (add (mul P d1 E1) (mul P d2 E2)))
    let piy := mul P PI (mul P Y t.Ai)
    let pis := mul P PI t.S
    let gbh1 := mul P QH (sub (neg (mul P (mulInt 2 piy) cs.1)) (mul P (mulInt 2 pis) cs.2))
    some (mul P t.C v0, mul P t.C (add gb1 gbh1))

def term2 (P n k : Nat) (t : PT) (Y : Ball) : Option Ball :=
  (expH P n (neg (mul P (mul P (piB P) t.A) (mul P (sub Y t.S) (sub Y t.S))))).bind fun E1 =>
  (expH P n (neg (mul P (mul P (piB P) t.A) (mul P (add Y t.S) (add Y t.S))))).bind fun E2 =>
  (expH P n (neg (mul P (piB P) (mul P (mul P Y Y) t.Ai)))).bind fun H =>
  (cosSinTurnC P n k (mul P t.S Y)).bind fun cs =>
    let PI := piB P
    let d1 := sub Y t.S
    let d2 := add Y t.S
    let pa := mul P PI t.A
    let QH := mul P t.Q H
    let pa2 := mul P pa pa
    let c1 := sub (mulInt 4 (mul P pa2 (mul P d1 d1))) (mulInt 2 pa)
    let c2 := sub (mulInt 4 (mul P pa2 (mul P d2 d2))) (mulInt 2 pa)
    let gb2 := add (mul P c1 E1) (mul P c2 E2)
    let piy := mul P PI (mul P Y t.Ai)
    let pis := mul P PI t.S
    let k1 := sub (sub (mulInt 4 (mul P piy piy)) (mulInt 2 (mul P PI t.Ai))) (mulInt 4 (mul P pis pis))
    let k2 := mulInt 8 (mul P pis piy)
    let gbh2 := mul P QH (add (mul P k1 cs.1) (mul P k2 cs.2))
    some (mul P t.C (add gb2 gbh2))

def sum01 (P n k : Nat) (Y : Ball) : List PT → Option (Ball × Ball)
  | [] => some (⟨0, 0⟩, ⟨0, 0⟩)
  | t :: L => (term01 P n k t Y).bind fun ab => (sum01 P n k Y L).bind fun cd =>
      some (add ab.1 cd.1, add ab.2 cd.2)

def sum2 (P n k : Nat) (Y : Ball) : List PT → Option Ball
  | [] => some ⟨0, 0⟩
  | t :: L => (term2 P n k t Y).bind fun a => (sum2 P n k Y L).bind fun c => some (add a c)

def ivOK (P n k : Nat) (pts : List PT) (lo hi : Int) : Bool :=
  let y0 := (lo + hi) / 2
  let η : Nat := (max (y0 - lo) (hi - y0)).toNat
  match sum2 P n k ⟨y0, η⟩ pts with
  | none => false
  | some G2 =>
    (match sum01 P n k ⟨y0, 0⟩ pts with
      | some (G0, G1) =>
        decide (0 < 2 * (G0.m - (G0.r : Int)) * ((2 ^ (2 * P) : Nat) : Int)
          - ((2 * G1.absHi * η * 2 ^ P : Nat) : Int) - ((G2.absHi * η * η : Nat) : Int))
      | none => false) ||
    (match sum01 P n k ⟨lo, 0⟩ pts with
      | some (G0, G1) =>
        decide (0 < G0.m - (G0.r : Int)) &&
        decide (0 < 2 * (G0.m - (G0.r : Int)) * ((2 ^ (2 * P) : Nat) : Int)
          + 2 * (G1.m - (G1.r : Int)) * (((hi - lo).toNat : Nat) : Int) * ((2 ^ P : Nat) : Int)
          - ((G2.absHi * (hi - lo).toNat * (hi - lo).toNat : Nat) : Int))
      | none => false)

def rangeOK (P n k : Nat) (pts : List PT) : Nat → Int → Int → Bool
  | 0, lo, hi => ivOK P n k pts lo hi
  | d + 1, lo, hi => ivOK P n k pts lo hi ||
      (rangeOK P n k pts d lo ((lo + hi) / 2) && rangeOK P n k pts d ((lo + hi) / 2) hi)

def piecesOK (P n k : Nat) (pts : List PT) (d : Nat) (w : Int) : Nat → Int → Bool
  | 0, _ => true
  | c + 1, lo => rangeOK P n k pts d lo (lo + w) && piecesOK P n k pts d w c (lo + w)

def tailBase (P : Nat) (T : PT) (YB : Ball) : Ball :=
  mul P (mul P (piB P) T.A) (mul P (sub YB T.S) (sub YB T.S))

def rpairB (P n : Nat) (T : PT) (YB : Ball) (t : PT) : Option Ball :=
  (expB' P n (add (neg (mul P (mul P (piB P) t.A) (mul P (sub YB t.S) (sub YB t.S)))) (tailBase P T YB))).bind
    fun e1 =>
  (expB' P n (add (neg (mul P (mul P (piB P) t.A) (mul P (add YB t.S) (add YB t.S)))) (tailBase P T YB))).bind
    fun e2 =>
  (expB' P n (add (neg (mul P (mul P (piB P) t.Ai) (mul P YB YB))) (tailBase P T YB))).bind fun e3 =>
    some (add (add e1 e2) (mul P t.Q e3))

def pairCondB (P : Nat) (T : PT) (YB : Ball) (t : PT) : Bool :=
  (sub t.A T.A).isPos &&
  (sub (mul P (sub t.A T.A) YB) (sub (mul P t.A t.S) (mul P T.A T.S))).isPos &&
  (sub (mul P (sub t.A T.A) YB) (sub (neg (mul P t.A t.S)) (mul P T.A T.S))).isPos &&
  (sub t.Ai T.A).isPos &&
  (sub (mul P (sub t.Ai T.A) YB) (neg (mul P T.A T.S))).isPos

def tailSumB (P n : Nat) (T : PT) (YB : Ball) : List PT → Option Ball
  | [] => some ⟨0, 0⟩
  | t :: L =>
    if pairCondB P T YB t then
      (rpairB P n T YB t).bind fun R => (tailSumB P n T YB L).bind fun S => some (add (mul P (absB t.C) R) S)
    else none

def tailOK (P n : Nat) (T : PT) (R : List PT) (YB : Ball) : Bool :=
  T.C.isPos && (sub T.Ai T.A).isPos && (sub (mul P (sub T.Ai T.A) YB) (neg (mul P T.A T.S))).isPos &&
  (match expB' P n (add (neg (mul P (mul P (piB P) T.Ai) (mul P YB YB))) (tailBase P T YB)),
      tailSumB P n T YB R with
    | some e3, some S => (sub (sub T.C (mul P T.C (mul P T.Q e3))) S).isPos
    | _, _ => false)

structure Cfg where
  P : Nat
  n : Nat
  k : Nat
  rn : Nat
  rd : Nat
  Yn : Nat
  Yd : Nat
  w : Nat
  cnt : Nat
  depth : Nat
deriving Repr

def checkUpper (c : Cfg) (data : List GT) : Bool :=
  match prepAll c.P data with
  | some (T :: R) =>
    let lo0 : Int := ((c.rn * 2 ^ c.P / c.rd : Nat) : Int)
    decide (0 < c.rn ∧ 0 < c.rd ∧ 0 < c.Yd ∧ 0 < c.w ∧ 0 < c.cnt) &&
    decide (c.Yn * 2 ^ c.P ≤ (c.rn * 2 ^ c.P / c.rd + c.cnt * c.w) * c.Yd) &&
    (match sum01 c.P c.n c.k ⟨0, 0⟩ (T :: R) with
      | some (G0, _) => G0.isNeg
      | none => false) &&
    tailOK c.P c.n T R (ofRat c.P c.Yn c.Yd) &&
    piecesOK c.P c.n c.k (T :: R) c.depth (c.w : Int) c.cnt lo0
  | _ => false

structure Seg where
  lo : Int
  w : Nat
  m : Nat
deriving Repr

def segOK (c : Cfg) (data : List GT) (s : Seg) : Bool :=
  match prepAll c.P data with
  | some pts => piecesOK c.P c.n c.k pts c.depth s.w s.m s.lo
  | none => false

def contigEnd : Int → List Seg → Option Int
  | lo, [] => some lo
  | lo, s :: ss => if s.lo = lo ∧ 0 < s.m ∧ 0 < s.w then contigEnd (s.lo + (s.m : Int) * (s.w : Int)) ss else none

def baseOK (c : Cfg) (data : List GT) (segs : List Seg) : Bool :=
  match prepAll c.P data with
  | some (T :: R) =>
    let lo0 : Int := ((c.rn * 2 ^ c.P / c.rd : Nat) : Int)
    decide (0 < c.rn ∧ 0 < c.rd ∧ 0 < c.Yd ∧ segs ≠ []) &&
    (match contigEnd lo0 segs with
      | some e => decide (((c.Yn * 2 ^ c.P : Nat) : Int) ≤ e * (c.Yd : Int))
      | none => false) &&
    (match sum01 c.P c.n c.k ⟨0, 0⟩ (T :: R) with
      | some (G0, _) => G0.isNeg
      | none => false) &&
    tailOK c.P c.n T R (ofRat c.P c.Yn c.Yd)
  | _ => false

end SignUnc.Chk
