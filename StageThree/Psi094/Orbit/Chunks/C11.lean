import Psi094.Orbit.Elab
namespace Psi094.Orbit.Pilot
open Data
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def value11 : Nat := proposeBlock 11
theorem ok11 : Nat.beq (rows low 12 g11) value11 = true := by decide +kernel
#print axioms ok11
end Psi094.Orbit.Pilot
