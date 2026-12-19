import Psi094.Orbit.Elab
namespace Psi094.Orbit.Pilot
open Data
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def value09 : Nat := proposeBlock 9
theorem ok09 : Nat.beq (rows low 12 g09) value09 = true := by decide +kernel
#print axioms ok09
end Psi094.Orbit.Pilot
