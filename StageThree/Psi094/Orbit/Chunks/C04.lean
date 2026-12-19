import Psi094.Orbit.Elab
namespace Psi094.Orbit.Pilot
open Data
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def value04 : Nat := proposeBlock 4
theorem ok04 : Nat.beq (rows low 12 g04) value04 = true := by decide +kernel
#print axioms ok04
end Psi094.Orbit.Pilot
