import Psi094.Orbit.Elab
namespace Psi094.Orbit.Pilot
open Data
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def value10 : Nat := proposeBlock 10
theorem ok10 : Nat.beq (rows low 12 g10) value10 = true := by decide +kernel
#print axioms ok10
end Psi094.Orbit.Pilot
