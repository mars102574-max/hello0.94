import Psi094.Orbit.Elab
namespace Psi094.Orbit.Pilot
open Data
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def value18 : Nat := proposeBlock 18
theorem ok18 : Nat.beq (rows low 12 g18) value18 = true := by decide +kernel
#print axioms ok18
end Psi094.Orbit.Pilot
