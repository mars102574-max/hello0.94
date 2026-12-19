import Psi094.Range32.Elab

namespace Psi094.Range32
open Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def m05 : List (Nat×Nat) := putPatterns 5
theorem ok05 : same ops05 m05 = true := by decide +kernel
#print axioms ok05
end Psi094.Range32
