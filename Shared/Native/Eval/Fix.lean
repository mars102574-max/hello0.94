/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/
module

public import Native.Eval.Encl
public import Enclosure.Defs
public import Enclosure.BinarySplit.Defs
public import Native.Eval.Const

@[expose] public section

namespace Native

structure Fx where
  c : Int
  r : Nat
  m : Nat
  deriving Repr

namespace Fx

def zero : Fx := ⟨0, 0, 0⟩

def ofInt (Q : Nat) (k : Int) : Fx := ⟨k * Q, 0, k.natAbs⟩

def add (a b : Fx) : Fx := ⟨a.c + b.c, a.r + b.r, a.m + b.m⟩

def neg (a : Fx) : Fx := ⟨-a.c, a.r, a.m⟩

def sub (a b : Fx) : Fx := ⟨a.c - b.c, a.r + b.r, a.m + b.m⟩

def smul (k : Int) (a : Fx) : Fx := ⟨k * a.c, k.natAbs * a.r, k.natAbs * a.m⟩

def mul (Q : Nat) (a b : Fx) : Fx :=
  ⟨a.c * b.c / (Q : Int), a.m * b.r + b.m * a.r + a.r * b.r / Q + 2, a.m * b.m⟩

def mulExact (Q : Nat) (a b : Fx) : Fx :=
  ⟨a.c * b.c / (Q : Int), (a.c.natAbs * b.r + b.c.natAbs * a.r + a.r * b.r) / Q + 2, a.m * b.m⟩

def divNat (k : Nat) (a : Fx) : Fx := ⟨a.c / (k : Int), a.r / k + 2, a.m / k + 1⟩

def tighten (Q : Nat) (a : Fx) : Fx := ⟨a.c, a.r, a.c.natAbs / Q + 1⟩

def addRad (a : Fx) (R : Nat) : Fx := ⟨a.c, a.r + R, a.m⟩

def absBound (a : Fx) : Nat := a.c.natAbs + a.r

def ofRat (neg : Bool) (a b Q : Nat) : Fx :=
  ⟨(if neg then -(a : Int) else a) * Q / (b : Int), 1, a / b + 1⟩

def ofEncl (Q : Nat) (e : Encl) : Option Fx :=
  if Nat.ble 1 e.cd && Nat.ble 1 e.rd then
    some ⟨(if e.neg then -(e.cn : Int) else e.cn) * Q / (e.cd : Int), (e.rn * Q) / e.rd + 2,
      e.cn / e.cd + 1⟩
  else none

def toEncl (Q : Nat) (a : Fx) : Encl := ⟨decide (a.c < 0), a.c.natAbs, Q, a.r, Q⟩

def ofBounds (Q a b : Nat) : Fx := ⟨((a + b) / 2 : Nat), b - (a + b) / 2, b / Q + 1⟩

def invPos (Q : Nat) (X : Fx) : Option Fx :=
  if Nat.ble 1 Q && decide ((X.r : Int) < X.c) then
    some (ofBounds Q (Q * Q / (X.c.toNat + X.r))
      ((Q * Q + (X.c.toNat - X.r) - 1) / (X.c.toNat - X.r)))
  else none

def inv (Q : Nat) (X : Fx) : Option Fx :=
  if X.c < 0 then (invPos Q (neg X)).map neg else invPos Q X

def sqrt (Q : Nat) (X : Fx) : Option Fx :=
  if Nat.ble 1 Q then
    some (ofBounds Q (Nat.sqrt ((X.c - X.r).toNat * Q)) (Nat.sqrt ((X.c + X.r).toNat * Q) + 1))
  else none

def cosSeries (Q : Nat) (X2 : Fx) : Nat → Fx × Fx
  | 0 => (ofInt Q 1, zero)
  | k + 1 =>
    let ts := cosSeries Q X2 k
    (divNat ((2 * k + 1) * (2 * k + 2)) (neg (mul Q ts.1 X2)), add ts.2 ts.1)

def sinSeries (Q : Nat) (X X2 : Fx) : Nat → Fx × Fx
  | 0 => (X, zero)
  | k + 1 =>
    let ts := sinSeries Q X X2 k
    (divNat ((2 * k + 2) * (2 * k + 3)) (neg (mul Q ts.1 X2)), add ts.2 ts.1)

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

@[inline] def remainder (Q D m : Nat) : Nat := (2 * Q + D ^ m * fact m - 1) / (D ^ m * fact m)

@[inline] def taylorOk (Q D N : Nat) (X : Fx) : Bool :=
  Nat.ble 1 Q && Nat.ble 1 D && Nat.ble 1 N && Nat.ble (D * X.absBound) Q

@[inline] def cosTaylor (Q D N : Nat) (X : Fx) : Option Fx :=
  if taylorOk Q D N X then
    some (tighten Q (addRad (cosSeries Q (mul Q X X) N).2 (remainder Q D (2 * N))))
  else none

@[inline] def sinTaylor (Q D N : Nat) (X : Fx) : Option Fx :=
  if taylorOk Q D N X then
    some (tighten Q (addRad (sinSeries Q X (mul Q X X) N).2 (remainder Q D (2 * N + 1))))
  else none

@[inline] def taylorPair (Q D N : Nat) (X : Fx) : Option (Fx × Fx) :=
  (cosTaylor Q D N X).bind fun C => (sinTaylor Q D N X).map fun S => (C, S)

def rotate (Q : Nat) (a b : Fx × Fx) : Fx × Fx :=
  (tighten Q (sub (mul Q a.1 b.1) (mul Q a.2 b.2)),
    tighten Q (add (mul Q a.2 b.1) (mul Q a.1 b.2)))

def nearestQuarter (X H : Fx) : Int :=
  if H.c ≤ 0 then 0 else (2 * X.c + H.c) / (2 * H.c)

def quadrantCos (j : Nat) (C S : Fx) : Fx :=
  match j % 4 with
  | 0 => C
  | 1 => neg S
  | 2 => neg C
  | _ => S

def quadrantSin (j : Nat) (C S : Fx) : Fx :=
  match j % 4 with
  | 0 => S
  | 1 => C
  | 2 => neg S
  | _ => neg C

def reduce (Q : Nat) (H : Fx) (g : Fx → Option (Fx × Fx)) (X : Fx) : Option (Fx × Fx) :=
  reduceAt (nearestQuarter X H) (g (tighten Q (sub X (smul (nearestQuarter X H) H))))
where
  reduceAt (k : Int) (o : Option (Fx × Fx)) : Option (Fx × Fx) :=
    o.map fun cs => (quadrantCos (k % 4).toNat cs.1 cs.2, quadrantSin (k % 4).toNat cs.1 cs.2)

def taylorTerms : Nat := 48

def cosSin (Q : Nat) (H X : Fx) : Option (Fx × Fx) := reduce Q H (taylorPair Q 1 taylorTerms) X

def tableScale : Nat := 128

def smallTerms : Nat := 14

def trigTable (Q : Nat) (H : Fx) : Array (Option (Fx × Fx)) :=
  Array.ofFn (n := 103) fun j => cosSin Q H (ofRat false j.1 tableScale Q)

def trigAt (tbl : Array (Option (Fx × Fx))) (j : Int) : Option (Fx × Fx) :=
  (tbl[j.natAbs]?.join).map fun cs => if j < 0 then (cs.1, neg cs.2) else cs

def tableIndex (Q : Nat) (Y : Fx) : Int := (2 * tableScale * Y.c + Q) / (2 * (Q : Int))

def nearTable (Q : Nat) (tbl : Array (Option (Fx × Fx))) (Y : Fx) : Option (Fx × Fx) :=
  nearAt Q tbl (tableIndex Q Y) Y
where
  nearAt (Q : Nat) (tbl : Array (Option (Fx × Fx))) (j : Int) (Y : Fx) : Option (Fx × Fx) :=
    (trigAt tbl j).bind fun a =>
      (taylorPair Q tableScale smallTerms
        (tighten Q (sub Y (ofRat (decide (j < 0)) j.natAbs tableScale Q)))).map (rotate Q a)

def cosSinT (Q : Nat) (H : Fx) (tbl : Array (Option (Fx × Fx))) (X : Fx) : Option (Fx × Fx) :=
  reduce Q H (nearTable Q tbl) X

end Fx

end Native
