import Psi094.Orbit.Elab
namespace Psi094.Orbit.Pilot
open Data
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def value15 : Nat := proposeBlock 15
theorem ok15 : Nat.beq (rows low 12 g15) value15 = true := by decide +kernel
#print axioms ok15
end Psi094.Orbit.Pilot
