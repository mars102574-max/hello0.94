import Psi094.Range34.Banks.B1
import Psi094.Range34.Masks.M07
import Psi094.Range34.Masks.M08
import Psi094.Range34.Masks.M09
import Psi094.Range34.Masks.M10
import Psi094.Range34.Masks.M11

namespace Psi094.Range34
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def batch5 : Patterns := Psi094.Range34.m07 ++ Psi094.Range34.m08 ++ Psi094.Range34.m09 ++ Psi094.Range34.m10 ++ Psi094.Range34.m11
def bank2 : Patterns := batch0 ++ batch1 ++ batch2 ++ batch3 ++ batch4 ++ batch5
def parts2 : List Patterns := [batch0, batch1, batch2, batch3, batch4, batch5]

open Lean Elab Term

elab "propose2" i:num : term => do
  let nat := Lean.mkConst ``Nat
  let cons := mkApp (Lean.mkConst ``List.cons [Level.zero]) nat
  let mut a := mkApp (Lean.mkConst ``List.nil [Level.zero]) nat
  for y in (proposals i.getNat parts2 0).reverse do
    a := mkApp2 cons (mkRawNatLit y) a
  return a

end Psi094.Range34
