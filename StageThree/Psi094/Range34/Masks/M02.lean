import Psi094.Range34.Elab
namespace Psi094.Range34
open Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def m02 : List (Nat×Nat) := put34 2
theorem ok02 : Psi094.Range32.same g02 m02 = true := by decide +kernel
#print axioms ok02
end Psi094.Range34
