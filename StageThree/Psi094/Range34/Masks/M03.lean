import Psi094.Range34.Elab
namespace Psi094.Range34
open Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def m03 : List (Nat×Nat) := put34 3
theorem ok03 : Psi094.Range32.same g03 m03 = true := by decide +kernel
#print axioms ok03
end Psi094.Range34
