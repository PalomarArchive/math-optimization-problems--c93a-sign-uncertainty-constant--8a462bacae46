module

/-
Adapted from Tejasvi Singh Tomar's `sign-uncertainty-constant` (v6, Apache License, Version 2.0).
Modified by G. Du, 2026, for Lean 4.36.0 and new certificate parameters; see NOTICE.
-/


@[expose] public section


namespace Ival

structure Ball where
  m : Int
  r : Nat
deriving Repr, Inhabited

namespace Ball

@[inline] def rnd2 (p : Int) (k : Nat) : Int := (p + ((2 ^ k / 2 : Nat) : Int)) / ((2 ^ k : Nat) : Int)

@[inline] def rndN (p : Int) (d : Nat) : Int := (p + ((d / 2 : Nat) : Int)) / (d : Int)

@[inline] def cdiv (n d : Nat) : Nat := (n + d - 1) / d

def ofInt (P : Nat) (n : Int) : Ball := ⟨n * ((2 ^ P : Nat) : Int), 0⟩

def ofRat (P : Nat) (num : Int) (den : Nat) : Ball := ⟨rndN (num * ((2 ^ P : Nat) : Int)) den, 1⟩

def add (a b : Ball) : Ball := ⟨a.m + b.m, a.r + b.r⟩
def neg (a : Ball) : Ball := ⟨-a.m, a.r⟩
def sub (a b : Ball) : Ball := ⟨a.m - b.m, a.r + b.r⟩

def mul (P : Nat) (a b : Ball) : Ball :=
  ⟨rnd2 (a.m * b.m) P, cdiv (a.m.natAbs * b.r + b.m.natAbs * a.r + a.r * b.r) (2 ^ P) + 1⟩

def mulInt (n : Int) (a : Ball) : Ball := ⟨n * a.m, n.natAbs * a.r⟩

def shr (k : Nat) (a : Ball) : Ball := ⟨rnd2 a.m k, cdiv a.r (2 ^ k) + 1⟩

def divNat (d : Nat) (a : Ball) : Ball := ⟨rndN a.m d, cdiv a.r d + 1⟩

@[inline] def absHi (a : Ball) : Nat := a.m.natAbs + a.r

@[inline] def isPos (a : Ball) : Bool := decide ((a.r : Int) < a.m)

@[inline] def isNeg (a : Ball) : Bool := decide (a.m + (a.r : Int) < 0)

@[inline] def lo (a : Ball) : Int := a.m - a.r
@[inline] def hi (a : Ball) : Int := a.m + a.r

def taylorAux (P : Nat) (alt : Bool) (x : Ball) : Nat → Nat → Ball → Ball → Ball → Ball × Ball
  | 0, _, _, ev, od => (ev, od)
  | fuel + 1, j, t, ev, od =>
    let ev' := if j % 2 == 0 then (if alt && j % 4 == 2 then sub ev t else add ev t) else ev
    let od' := if j % 2 == 1 then (if alt && j % 4 == 3 then sub od t else add od t) else od
    taylorAux P alt x fuel (j + 1) (divNat (j + 1) (mul P t x)) ev' od'

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

def remBound (P n mh : Nat) : Nat :=
  cdiv (mh ^ n * (n + 1)) (fact n * n * 2 ^ (P * (n - 1)))

def expSmall (P n : Nat) (x : Ball) : Option Ball :=
  if x.absHi ≤ 2 ^ P ∧ 0 < n then
    let (ev, od) := taylorAux P false x n 0 (ofInt P 1) ⟨0, 0⟩ ⟨0, 0⟩
    let s := add ev od
    some ⟨s.m, s.r + remBound P n x.absHi⟩
  else none

def sqIter (P : Nat) : Nat → Ball → Ball
  | 0, a => a
  | k + 1, a => sqIter P k (mul P a a)

def findShift (P h : Nat) : Nat → Nat → Nat
  | 0, k => k
  | fuel + 1, k => if 2 * h ≤ 2 ^ (P + k) then k else findShift P h fuel (k + 1)

def expB (P n : Nat) (x : Ball) : Option Ball :=
  let k := findShift P x.absHi 64 0
  match expSmall P n (shr k x) with
  | some e => some (sqIter P k e)
  | none => none

def expB' (P n : Nat) (x : Ball) : Option Ball :=
  if x.hi ≤ -((P : Int) * ((2 ^ P : Nat) : Int)) then some ⟨0, 1⟩ else expB P n x

def absB (a : Ball) : Ball := ⟨a.m.natAbs, a.r⟩

def hullB (a b : Ball) : Ball :=
  let lo := min a.lo b.lo
  let hi := max a.hi b.hi
  let m := (lo + hi) / 2
  ⟨m, (max (hi - m) (m - lo)).toNat⟩

def expH (P n : Nat) (x : Ball) : Option Ball :=
  (expB' P n ⟨x.m - x.r, 0⟩).bind fun e1 => (expB' P n ⟨x.m + x.r, 0⟩).bind fun e2 => some (hullB e1 e2)

def piB (P : Nat) : Ball :=
  ⟨rndN (628318530717958647693 * ((2 ^ P : Nat) : Int)) (2 * 10 ^ 20),
    cdiv (2 ^ P) (2 * 10 ^ 20) + 1⟩

def cosSinSmall (P n : Nat) (θ : Ball) : Option (Ball × Ball) :=
  if θ.absHi ≤ 2 ^ P ∧ 0 < n then
    let (ev, od) := taylorAux P true θ n 0 (ofInt P 1) ⟨0, 0⟩ ⟨0, 0⟩
    let e := remBound P n θ.absHi
    some (⟨ev.m, ev.r + e⟩, ⟨od.m, od.r + e⟩)
  else none

def dblIter (P : Nat) : Nat → Ball × Ball → Ball × Ball
  | 0, cs => cs
  | k + 1, (c, s) => dblIter P k (sub (mul P c c) (mul P s s), mulInt 2 (mul P c s))

def fracTurn (P : Nat) (u : Ball) : Ball := ⟨u.m - rnd2 u.m P * ((2 ^ P : Nat) : Int), u.r⟩

def turnArg (P k : Nat) (u : Ball) : Ball := shr k (mul P (mulInt 2 (piB P)) (fracTurn P u))

def cosSinTurn (P n k : Nat) (u : Ball) : Option (Ball × Ball) :=
  (cosSinSmall P n (turnArg P k u)).map (dblIter P k)

def cosSinTurnC (P n k : Nat) (u : Ball) : Option (Ball × Ball) :=
  (cosSinTurn P n k ⟨u.m, 0⟩).map fun cs =>
    (⟨cs.1.m, cs.1.r + cdiv (u.r * 62832) 10000⟩, ⟨cs.2.m, cs.2.r + cdiv (u.r * 62832) 10000⟩)

end Ball
structure CDisc where
  cr : Int
  ci : Int
  r : Nat
deriving Repr, Inhabited

namespace CDisc

open Ball

def cabsHi (P : Nat) (z : CDisc) : Nat := cdiv (2 ^ (2 * P) + (z.cr * z.cr + z.ci * z.ci).toNat) (2 * 2 ^ P)

def ofBalls (c s : Ball) : CDisc := ⟨c.m, s.m, c.r + s.r⟩

def re (z : CDisc) : Ball := ⟨z.cr, z.r⟩
def im (z : CDisc) : Ball := ⟨z.ci, z.r⟩

def mul (P : Nat) (z w : CDisc) : CDisc :=
  ⟨rnd2 (z.cr * w.cr - z.ci * w.ci) P, rnd2 (z.cr * w.ci + z.ci * w.cr) P,
    cdiv (z.cabsHi P * w.r + w.cabsHi P * z.r + z.r * w.r) (2 ^ P) + 2⟩

end CDisc
end Ival
