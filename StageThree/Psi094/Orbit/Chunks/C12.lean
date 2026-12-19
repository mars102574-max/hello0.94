import Psi094.Orbit.Elab
namespace Psi094.Orbit.Pilot
open Data
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def value12 : Nat := proposeBlock 12
theorem ok12 : Nat.beq (rows low 12 g12) value12 = true := by decide +kernel
#print axioms ok12
end Psi094.Orbit.Pilot
