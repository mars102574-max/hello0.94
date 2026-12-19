import Psi094.Range32.Elab

namespace Psi094.Range32
open Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def m01 : List (Nat×Nat) := putPatterns 1
theorem ok01 : same ops01 m01 = true := by decide +kernel
#print axioms ok01
end Psi094.Range32
