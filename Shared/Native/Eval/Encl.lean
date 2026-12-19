/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/
module

public import Enclosure.Defs
public import Enclosure.BinarySplit.Defs

@[expose] public section

namespace Native

open Enclosure

structure Encl where
  neg : Bool
  cn : Nat
  cd : Nat
  rn : Nat
  rd : Nat
  deriving Repr, DecidableEq

namespace Encl

def denomsPos (e : Encl) : Bool := Nat.ble (nat_lit 1) e.cd && Nat.ble (nat_lit 1) e.rd

def const (neg : Bool) (cn cd : Nat) : Encl := ⟨neg, cn, cd, nat_lit 0, nat_lit 1⟩

def negate (e : Encl) : Encl := ⟨!e.neg, e.cn, e.cd, e.rn, e.rd⟩

def addCentre (x y : Encl) : Bool × Nat :=
  let p := ((numPos x.neg x.cn).mul y.cd).add ((numPos y.neg y.cn).mul x.cd)
  let m := ((numNeg x.neg x.cn).mul y.cd).add ((numNeg y.neg y.cn).mul x.cd)
  if Nat.ble m p then (false, p.sub m) else (true, m.sub p)

def add (x y : Encl) : Option Encl :=
  let c := addCentre x y
  if x.denomsPos && y.denomsPos &&
      Nat.beq (((numPos c.1 c.2).add ((numNeg x.neg x.cn).mul y.cd)).add
                ((numNeg y.neg y.cn).mul x.cd))
              (((numNeg c.1 c.2).add ((numPos x.neg x.cn).mul y.cd)).add
                ((numPos y.neg y.cn).mul x.cd)) then
    some ⟨c.1, c.2, x.cd.mul y.cd, (x.rn.mul y.rd).add (y.rn.mul x.rd), x.rd.mul y.rd⟩
  else none

def sub (x y : Encl) : Option Encl := add x y.negate

def mul (x y : Encl) : Option Encl :=
  if x.denomsPos && y.denomsPos then
    some ⟨Bool.xor x.neg y.neg, x.cn.mul y.cn, x.cd.mul y.cd,
      ((((x.cn.mul y.rn).mul y.cd).mul x.rd).add (((y.cn.mul x.rn).mul x.cd).mul y.rd)).add
        (((x.rn.mul y.rn).mul x.cd).mul y.cd),
      ((x.cd.mul y.cd).mul x.rd).mul y.rd⟩
  else none

def recentre (e : Encl) (Q : Nat) : Option Encl :=
  let cn' := (e.cn.mul Q).div e.cd
  let num := (e.rn.mul (e.cd.mul Q)).add (((e.cn.mul Q).sub (cn'.mul e.cd)).mul e.rd)
  let den := e.rd.mul e.cd
  let rn' := (num.add (den.sub (nat_lit 1))).div den
  if recentreOk e.cn e.cd e.rn e.rd cn' Q rn' Q then some ⟨e.neg, cn', Q, rn', Q⟩ else none

def invPos (e : Encl) (Q : Nat) : Option Encl :=
  let lo := (e.cn.mul e.rd).sub (e.rn.mul e.cd)
  let hi := (e.cn.mul e.rd).add (e.rn.mul e.cd)
  let qcr := Q.mul (e.cd.mul e.rd)
  let a := qcr.div hi
  let b := (qcr.add (lo.sub (nat_lit 1))).div lo
  if !e.neg && e.denomsPos && Nat.ble (nat_lit 1) Q &&
      Nat.blt (e.rn.mul e.cd) (e.cn.mul e.rd) &&
      Nat.ble (a.mul hi) qcr && Nat.ble qcr (b.mul lo) then
    some ⟨false, a.add b, Nat.mul (nat_lit 2) Q, b.sub a, Nat.mul (nat_lit 2) Q⟩
  else none

def inv (e : Encl) (Q : Nat) : Option Encl :=
  if e.neg then (invPos e.negate Q).map negate else invPos e Q

def sqrt (e : Encl) (Q : Nat) : Option Encl :=
  let lo := (e.cn.mul e.rd).sub (e.rn.mul e.cd)
  let hi := (e.cn.mul e.rd).add (e.rn.mul e.cd)
  let cr := e.cd.mul e.rd
  let a := Nat.sqrt ((lo.mul (Q.pow 2)).div cr)
  let b := (Nat.sqrt (((hi.mul (Q.pow 2)).add (cr.sub (nat_lit 1))).div cr)).add (nat_lit 1)
  if !e.neg && e.denomsPos && Nat.ble (nat_lit 1) Q &&
      Nat.ble (e.rn.mul e.cd) (e.cn.mul e.rd) &&
      Nat.ble ((a.pow 2).mul cr) (lo.mul (Q.pow 2)) &&
      Nat.ble (hi.mul (Q.pow 2)) ((b.pow 2).mul cr) then
    some ⟨false, a.add b, Nat.mul (nat_lit 2) Q, b.sub a, Nat.mul (nat_lit 2) Q⟩
  else none

def hullOk (e₁ e₂ R : Encl) : Bool :=
  Nat.ble 1 e₁.cd && Nat.ble 1 e₁.rd && Nat.ble 1 e₂.cd && Nat.ble 1 e₂.rd &&
  Nat.ble 1 R.cd && Nat.ble 1 R.rd &&
  Nat.ble ((((numPos R.neg R.cn).mul ((R.rd.mul e₁.cd).mul e₁.rd)).add
      ((numNeg e₁.neg e₁.cn).mul ((R.cd.mul R.rd).mul e₁.rd))).add
      (e₁.rn.mul ((R.cd.mul R.rd).mul e₁.cd)))
    ((((numPos e₁.neg e₁.cn).mul ((R.cd.mul R.rd).mul e₁.rd)).add
      ((numNeg R.neg R.cn).mul ((R.rd.mul e₁.cd).mul e₁.rd))).add
      (R.rn.mul ((R.cd.mul e₁.cd).mul e₁.rd))) &&
  Nat.ble ((((numPos e₂.neg e₂.cn).mul ((R.cd.mul R.rd).mul e₂.rd)).add
      ((numNeg R.neg R.cn).mul ((R.rd.mul e₂.cd).mul e₂.rd))).add
      (e₂.rn.mul ((R.cd.mul R.rd).mul e₂.cd)))
    ((((numPos R.neg R.cn).mul ((R.rd.mul e₂.cd).mul e₂.rd)).add
      ((numNeg e₂.neg e₂.cn).mul ((R.cd.mul R.rd).mul e₂.rd))).add
      (R.rn.mul ((R.cd.mul e₂.cd).mul e₂.rd)))

def floorDiv (n : Int) (d : Nat) : Int := Int.fdiv n d

def hullFields (e₁ e₂ : Encl) (Q : Nat) : Encl :=
  let s₁ : Int := if e₁.neg then -(e₁.cn : Int) else e₁.cn
  let s₂ : Int := if e₂.neg then -(e₂.cn : Int) else e₂.cn
  let L := floorDiv ((s₁ * e₁.rd - e₁.rn * e₁.cd) * Q) (e₁.cd * e₁.rd)
  let H := -floorDiv (-((s₂ * e₂.rd + e₂.rn * e₂.cd) * Q)) (e₂.cd * e₂.rd)
  let m := floorDiv (L + H) 2
  let r := max (m - L) (H - m)
  ⟨decide (m < 0), m.natAbs, Q, r.toNat, Q⟩

def hull (e₁ e₂ : Encl) (Q : Nat) : Option Encl :=
  let R := hullFields e₁ e₂ Q
  if hullOk e₁ e₂ R then some R else none

def addR (x y : Encl) (Q : Nat) : Option Encl := (add x y).bind (recentre · Q)

def subR (x y : Encl) (Q : Nat) : Option Encl := (sub x y).bind (recentre · Q)

def mulR (x y : Encl) (Q : Nat) : Option Encl := (mul x y).bind (recentre · Q)

end Encl

end Native
