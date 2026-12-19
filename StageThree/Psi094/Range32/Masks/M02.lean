import Psi094.Range32.Elab

namespace Psi094.Range32
open Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def m02 : List (Nat×Nat) := putPatterns 2
theorem ok02 : same ops02 m02 = true := by decide +kernel
#print axioms ok02
end Psi094.Range32
