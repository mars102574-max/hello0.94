import Psi094.Orbit.Elab
namespace Psi094.Orbit.Pilot
open Data
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def value00 : Nat := proposeBlock 0
theorem ok00 : Nat.beq (rows low 12 g00) value00 = true := by decide +kernel
#print axioms ok00
end Psi094.Orbit.Pilot
