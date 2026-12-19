import Psi094.Orbit.Elab
namespace Psi094.Orbit.Pilot
open Data
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def value16 : Nat := proposeBlock 16
theorem ok16 : Nat.beq (rows low 12 g16) value16 = true := by decide +kernel
#print axioms ok16
end Psi094.Orbit.Pilot
