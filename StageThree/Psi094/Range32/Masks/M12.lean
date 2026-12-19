import Psi094.Range32.Elab

namespace Psi094.Range32
open Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def m12 : List (Nat×Nat) := putPatterns 12
theorem ok12 : same ops12 m12 = true := by decide +kernel
#print axioms ok12
end Psi094.Range32
