import Psi094.Orbit.Elab
namespace Psi094.Orbit.Pilot
open Data
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def value14 : Nat := proposeBlock 14
theorem ok14 : Nat.beq (rows low 12 g14) value14 = true := by decide +kernel
#print axioms ok14
end Psi094.Orbit.Pilot
