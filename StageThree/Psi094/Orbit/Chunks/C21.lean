import Psi094.Orbit.Elab
namespace Psi094.Orbit.Pilot
open Data
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def value21 : Nat := proposeBlock 21
theorem ok21 : Nat.beq (rows low 12 g21) value21 = true := by decide +kernel
#print axioms ok21
end Psi094.Orbit.Pilot
