import Psi094.Orbit.Elab
namespace Psi094.Orbit.Pilot
open Data
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def value17 : Nat := proposeBlock 17
theorem ok17 : Nat.beq (rows low 12 g17) value17 = true := by decide +kernel
#print axioms ok17
end Psi094.Orbit.Pilot
