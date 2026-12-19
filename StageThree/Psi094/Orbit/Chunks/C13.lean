import Psi094.Orbit.Elab
namespace Psi094.Orbit.Pilot
open Data
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def value13 : Nat := proposeBlock 13
theorem ok13 : Nat.beq (rows low 12 g13) value13 = true := by decide +kernel
#print axioms ok13
end Psi094.Orbit.Pilot
