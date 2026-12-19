import Psi094.Range34.Elab
namespace Psi094.Range34
open Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def m00 : List (Nat×Nat) := put34 0
theorem ok00 : Psi094.Range32.same g00 m00 = true := by decide +kernel
#print axioms ok00
end Psi094.Range34
