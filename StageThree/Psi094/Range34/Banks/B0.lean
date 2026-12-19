import Psi094.Range32.Bank
import Psi094.Range34.Stitch
import Psi094.Range34.Masks.M00
import Psi094.Range34.Masks.M01
import Psi094.Range34.Masks.M02

namespace Psi094.Range34
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def batch0 : Patterns := Psi094.Range32.m00 ++ Psi094.Range32.m01 ++ Psi094.Range32.m02 ++ Psi094.Range32.m03
def batch1 : Patterns := Psi094.Range32.m04 ++ Psi094.Range32.m05 ++ Psi094.Range32.m06 ++ Psi094.Range32.m07
def batch2 : Patterns := Psi094.Range32.m08 ++ Psi094.Range32.m09 ++ Psi094.Range32.m10 ++ Psi094.Range32.m11
def batch3 : Patterns := Psi094.Range32.m12 ++ Psi094.Range34.m00 ++ Psi094.Range34.m01 ++ Psi094.Range34.m02
def bank0 : Patterns := batch0 ++ batch1 ++ batch2 ++ batch3
def parts0 : List Patterns := [batch0, batch1, batch2, batch3]

open Lean Elab Term

elab "propose0" i:num : term => do
  let nat := Lean.mkConst ``Nat
  let cons := mkApp (Lean.mkConst ``List.cons [Level.zero]) nat
  let mut a := mkApp (Lean.mkConst ``List.nil [Level.zero]) nat
  for y in (proposals i.getNat parts0 0).reverse do
    a := mkApp2 cons (mkRawNatLit y) a
  return a

end Psi094.Range34
