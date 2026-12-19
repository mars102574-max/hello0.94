import Psi094.Orbit.Elab
namespace Psi094.Orbit.Pilot
open Data
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def value22 : Nat := proposeBlock 22
theorem ok22 : Nat.beq (rows low 12 g22) value22 = true := by decide +kernel
#print axioms ok22
end Psi094.Orbit.Pilot
