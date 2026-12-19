import Psi094.Range34.Elab
namespace Psi094.Range34
open Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def m06 : List (Nat×Nat) := put34 6
theorem ok06 : Psi094.Range32.same g06 m06 = true := by decide +kernel
#print axioms ok06
end Psi094.Range34
