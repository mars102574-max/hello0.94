import Psi094.Orbit.Elab
namespace Psi094.Orbit.Pilot
open Data
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def value03 : Nat := proposeBlock 3
theorem ok03 : Nat.beq (rows low 12 g03) value03 = true := by decide +kernel
#print axioms ok03
end Psi094.Orbit.Pilot
