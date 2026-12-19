import Psi094.Range34.Elab
namespace Psi094.Range34
open Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def m09 : List (Nat×Nat) := put34 9
theorem ok09 : Psi094.Range32.same g09 m09 = true := by decide +kernel
#print axioms ok09
end Psi094.Range34
