import Psi094.Orbit.Elab
namespace Psi094.Orbit.Pilot
open Data
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def value08 : Nat := proposeBlock 8
theorem ok08 : Nat.beq (rows low 12 g08) value08 = true := by decide +kernel
#print axioms ok08
end Psi094.Orbit.Pilot
