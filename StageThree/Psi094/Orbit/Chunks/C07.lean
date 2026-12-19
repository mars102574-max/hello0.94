import Psi094.Orbit.Elab
namespace Psi094.Orbit.Pilot
open Data
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def value07 : Nat := proposeBlock 7
theorem ok07 : Nat.beq (rows low 12 g07) value07 = true := by decide +kernel
#print axioms ok07
end Psi094.Orbit.Pilot
