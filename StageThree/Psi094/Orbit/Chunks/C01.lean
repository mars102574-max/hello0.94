import Psi094.Orbit.Elab
namespace Psi094.Orbit.Pilot
open Data
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def value01 : Nat := proposeBlock 1
theorem ok01 : Nat.beq (rows low 12 g01) value01 = true := by decide +kernel
#print axioms ok01
end Psi094.Orbit.Pilot
