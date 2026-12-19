import Psi094.Range34.Banks.B1

namespace Psi094.Range34.Narrow.N1
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def g0 : Patterns := Psi094.Range32.m00 ++ Psi094.Range32.m01
def g1 : Patterns := Psi094.Range32.m02 ++ Psi094.Range32.m03
def g2 : Patterns := Psi094.Range32.m04 ++ Psi094.Range32.m05
def g3 : Patterns := Psi094.Range32.m06 ++ Psi094.Range32.m07
def g4 : Patterns := Psi094.Range32.m08 ++ Psi094.Range32.m09
def g5 : Patterns := Psi094.Range32.m10 ++ Psi094.Range32.m11
def g6 : Patterns := Psi094.Range32.m12 ++ Psi094.Range34.m00
def g7 : Patterns := Psi094.Range34.m01 ++ Psi094.Range34.m02
def g8 : Patterns := Psi094.Range34.m03 ++ Psi094.Range34.m04
def g9 : Patterns := Psi094.Range34.m05 ++ Psi094.Range34.m06
def split : Patterns := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9
def pieces : List Patterns := [g0, g1, g2, g3, g4, g5, g6, g7, g8, g9]

theorem same : bank1 = split := by
  simp only [bank1, batch0, batch1, batch2, batch3, batch4, split, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, List.append_assoc]

open Lean Elab Term
elab "mkN34_1" i:num : term => do
  let nat := Lean.mkConst ``Nat
  let cons := mkApp (Lean.mkConst ``List.cons [Level.zero]) nat
  let mut a := mkApp (Lean.mkConst ``List.nil [Level.zero]) nat
  for y in (proposals i.getNat pieces 0).reverse do
    a := mkApp2 cons (mkRawNatLit y) a
  return a
#print axioms same
end Psi094.Range34.Narrow.N1
