import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0080
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1241513984,1243611136]. -/
theorem ok :
    finalOK (runWide bank 592 ⟨1365042340129609699622,1365043325477388359136,23023329424842,23023335129372,p0080,true⟩)
      1367342992861142788078 1367343978960233250073 23025185139066 23025190847692 = true := by decide +kernel

end Psi094.Range32.Chunks.C0080
