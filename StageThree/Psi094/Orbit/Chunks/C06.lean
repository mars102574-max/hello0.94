import Psi094.Orbit.Elab
namespace Psi094.Orbit.Pilot
open Data
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def value06 : Nat := proposeBlock 6
theorem ok06 : Nat.beq (rows low 12 g06) value06 = true := by decide +kernel
#print axioms ok06
end Psi094.Orbit.Pilot
