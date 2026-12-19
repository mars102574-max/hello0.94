import Psi094.Orbit.Elab
namespace Psi094.Orbit.Pilot
open Data
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def value19 : Nat := proposeBlock 19
theorem ok19 : Nat.beq (rows low 12 g19) value19 = true := by decide +kernel
#print axioms ok19
end Psi094.Orbit.Pilot
