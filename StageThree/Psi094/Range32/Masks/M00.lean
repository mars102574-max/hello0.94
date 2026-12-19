import Psi094.Range32.Elab

namespace Psi094.Range32
open Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def m00 : List (Nat×Nat) := putPatterns 0
theorem ok00 : same ops00 m00 = true := by decide +kernel
#print axioms ok00
end Psi094.Range32
