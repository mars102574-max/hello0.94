import Psi094.Orbit.Elab
namespace Psi094.Orbit.Pilot
open Data
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def value02 : Nat := proposeBlock 2
theorem ok02 : Nat.beq (rows low 12 g02) value02 = true := by decide +kernel
#print axioms ok02
end Psi094.Orbit.Pilot
