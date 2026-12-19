/-
Copyright (c) 2026 Bhavik Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bhavik Mehta
-/
module

public import Lean

@[expose] public section

namespace BSN

open Lean

meta def reflBoolTrue : Expr :=
  mkApp2 (.const ``Eq.refl [.succ .zero]) (.const ``Bool []) (.const ``Bool.true [])

structure NatLitKey where
  val : Nat

meta instance : BEq NatLitKey := ⟨fun a b => a.val == b.val⟩
meta instance : Hashable NatLitKey := ⟨fun a => UInt64.ofNat (a.val % 18446744073709551557)⟩

meta initialize natLitCache : IO.Ref (Lean.PersistentHashMap NatLitKey Expr) ← IO.mkRef {}

private meta unsafe def natLitSharedImpl (n : Nat) : Expr :=
  if n < 9223372036854775808 then
    mkRawNatLit n
  else
    unsafeBaseIO do
      match (← natLitCache.get).find? ⟨n⟩ with
      | some e => return e
      | none =>
        let e := mkRawNatLit n
        natLitCache.modify (·.insert ⟨n⟩ e)
        return e

@[implemented_by natLitSharedImpl]
meta def natLitShared (n : Nat) : Expr := mkRawNatLit n

meta def gcdPow2 (n B : Nat) : Nat :=
  let m := n % B
  if m == 0 then B else m - Nat.land m (m - 1)

meta def renormBits : Nat := 1024

meta def roundFieldsAt (cn cd rn rd B : Nat) : Nat × Nat × Nat × Nat :=
  let cnF := (cn * B) / cd
  let cnErr := cn * B - cnF * cd
  let Nnum := rn * (cd * B) + cnErr * rd
  let Dden := rd * (cd * B)
  let rnF := (Nnum * B + Dden - 1) / Dden
  let gc := gcdPow2 cnF B
  let gr := gcdPow2 rnF B
  (cnF / gc, B / gc, rnF / gr, B / gr)

meta def renormFields? (cn cd rn rd : Nat) : Option (Nat × Nat × Nat × Nat) :=
  let e :=
    if cn != 0 then cd.log2 - cn.log2
    else if rn != 0 then rd.log2 - rn.log2
    else 0
  let B := 2 ^ (renormBits + min e 4096)
  if cd ≤ B && rd ≤ B then
    none
  else
    some (roundFieldsAt cn cd rn rd B)

end BSN
