import Psi094.Range34.Elab
namespace Psi094.Range34
open Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def m10 : List (Nat×Nat) := put34 10
theorem ok10 : Psi094.Range32.same g10 m10 = true := by decide +kernel
#print axioms ok10
end Psi094.Range34
