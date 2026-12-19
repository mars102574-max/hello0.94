import Psi094.Range34.Elab
namespace Psi094.Range34
open Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def m04 : List (Nat×Nat) := put34 4
theorem ok04 : Psi094.Range32.same g04 m04 = true := by decide +kernel
#print axioms ok04
end Psi094.Range34
