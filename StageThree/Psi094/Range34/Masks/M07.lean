import Psi094.Range34.Elab
namespace Psi094.Range34
open Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def m07 : List (Nat×Nat) := put34 7
theorem ok07 : Psi094.Range32.same g07 m07 = true := by decide +kernel
#print axioms ok07
end Psi094.Range34
