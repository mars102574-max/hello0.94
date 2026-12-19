import Psi094.Range34.Elab
namespace Psi094.Range34
open Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def m11 : List (Nat×Nat) := put34 11
theorem ok11 : Psi094.Range32.same g11 m11 = true := by decide +kernel
#print axioms ok11
end Psi094.Range34
