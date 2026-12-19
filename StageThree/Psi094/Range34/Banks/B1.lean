import Psi094.Range34.Banks.B0
import Psi094.Range34.Masks.M03
import Psi094.Range34.Masks.M04
import Psi094.Range34.Masks.M05
import Psi094.Range34.Masks.M06

namespace Psi094.Range34
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def batch4 : Patterns := Psi094.Range34.m03 ++ Psi094.Range34.m04 ++ Psi094.Range34.m05 ++ Psi094.Range34.m06
def bank1 : Patterns := batch0 ++ batch1 ++ batch2 ++ batch3 ++ batch4
def parts1 : List Patterns := [batch0, batch1, batch2, batch3, batch4]

open Lean Elab Term

elab "propose1" i:num : term => do
  let nat := Lean.mkConst ``Nat
  let cons := mkApp (Lean.mkConst ``List.cons [Level.zero]) nat
  let mut a := mkApp (Lean.mkConst ``List.nil [Level.zero]) nat
  for y in (proposals i.getNat parts1 0).reverse do
    a := mkApp2 cons (mkRawNatLit y) a
  return a

end Psi094.Range34
