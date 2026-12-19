import Psi094.Orbit.Elab
namespace Psi094.Orbit.Pilot
open Data
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def value20 : Nat := proposeBlock 20
theorem ok20 : Nat.beq (rows low 12 g20) value20 = true := by decide +kernel
#print axioms ok20
end Psi094.Orbit.Pilot
