import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0850
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2856321024,2858418176]. -/
theorem ok :
    finalOK (runWide bank 1362 ⟨3140565360730550564291,3140566999605706936861,23939444055171,23939452913622,p0850,true⟩)
      3142871905101585631191 3142873544950000011028 23940251033950 23940259896497 = true := by decide +kernel

end Psi094.Range32.Chunks.C0850
