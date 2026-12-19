import Psi094.Range32.Bank
import Psi094.Range34.Stitch

/-! Same mask and state update as the 32-bit checker. Split only the long
kernel reductions, so independent full replays fit in a single cgroup. -/
namespace Psi094.Range32.Parallel
open Psi094.Range34
open Buthe.Opt.Stage3MidRangeKernel
set_option maxRecDepth 262144

def a : Patterns := m00 ++ m01 ++ m02 ++ m03
def b : Patterns := m04 ++ m05 ++ m06 ++ m07
def c : Patterns := m08 ++ m09 ++ m10 ++ m11
def d : Patterns := m12
def parts : List Patterns := [a,b,c,d]

theorem eq : bank = a ++ b ++ c ++ d := by
  simp only [bank,a,b,c,d,List.append_assoc]

theorem done {i z ql qh ml mh : Nat} {st : WalkState}
    (h : Link (Nat.mul i width) (a ++ b ++ c ++ d) 0 z)
    (k : finalOK (walk i z st) ql qh ml mh = true) :
    finalOK (runWide bank i st) ql qh ml mh = true := by
  rw [eq]
  exact finish (i:=i) h k

open Lean Elab Term
elab "proposeMask32" i:num : term => do
  let nat := Lean.mkConst ``Nat
  let cons := mkApp (Lean.mkConst ``List.cons [Level.zero]) nat
  let mut r := mkApp (Lean.mkConst ``List.nil [Level.zero]) nat
  for y in (proposals i.getNat parts 0).reverse do
    r := mkApp2 cons (mkRawNatLit y) r
  return r

#print axioms done
end Psi094.Range32.Parallel
