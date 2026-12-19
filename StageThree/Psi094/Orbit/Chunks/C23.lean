import Psi094.Orbit.Elab
namespace Psi094.Orbit.Pilot
open Data
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def value23 : Nat := proposeBlock 23
theorem ok23 : Nat.beq (rows low 12 g23) value23 = true := by decide +kernel
#print axioms ok23
end Psi094.Orbit.Pilot
