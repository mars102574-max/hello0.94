import Psi094.Range34.Elab
namespace Psi094.Range34
open Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def m05 : List (Nat×Nat) := put34 5
theorem ok05 : Psi094.Range32.same g05 m05 = true := by decide +kernel
#print axioms ok05
end Psi094.Range34
