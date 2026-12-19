import Psi094.Range34.Elab
namespace Psi094.Range34
open Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def m08 : List (Nat×Nat) := put34 8
theorem ok08 : Psi094.Range32.same g08 m08 = true := by decide +kernel
#print axioms ok08
end Psi094.Range34
