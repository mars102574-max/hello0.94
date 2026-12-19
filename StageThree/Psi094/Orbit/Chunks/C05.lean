import Psi094.Orbit.Elab
namespace Psi094.Orbit.Pilot
open Data
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def value05 : Nat := proposeBlock 5
theorem ok05 : Nat.beq (rows low 12 g05) value05 = true := by decide +kernel
#print axioms ok05
end Psi094.Orbit.Pilot
