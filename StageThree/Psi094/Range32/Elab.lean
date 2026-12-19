import Lean.Elab.Term
import Psi094.Range32.Data

/-! Reify a finite list of initial patterns. This term elaborator proposes
    Nat literals only. Its output is checked again by the kernel in each
    Masks.Mxx, independently of the elaborator. -/
namespace Psi094.Range32
open Lean Elab Term Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def groups : List (List Nat) := [ops00, ops01, ops02, ops03, ops04, ops05, ops06, ops07, ops08, ops09, ops10, ops11, ops12]

elab "putPatterns" i:num : term => do
  let nat := Lean.mkConst ``Nat
  let pair := mkApp2 (Lean.mkConst ``Prod [Level.zero, Level.zero]) nat nat
  let cons := mkApp (Lean.mkConst ``List.cons [Level.zero]) pair
  let mk := mkApp2 (Lean.mkConst ``Prod.mk [Level.zero, Level.zero]) nat nat
  let mut a := mkApp (Lean.mkConst ``List.nil [Level.zero]) pair
  for d in (groups[i.getNat]?.getD []).reverse do
    let x := Psi094.Billion.pattern bits d
    a := mkApp2 cons (mkApp2 mk (mkRawNatLit d) (mkRawNatLit x)) a
  return a

end Psi094.Range32
