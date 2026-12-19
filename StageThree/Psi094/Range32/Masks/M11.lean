import Psi094.Range32.Elab

namespace Psi094.Range32
open Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def m11 : List (Nat×Nat) := putPatterns 11
theorem ok11 : same ops11 m11 = true := by decide +kernel
#print axioms ok11
end Psi094.Range32
