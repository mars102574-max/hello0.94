import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0895
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2950692864,2952790016]. -/
theorem ok :
    finalOK (runWide bank 1407 ⟨3244334424468982802131,3244336109175492308514,23975184205243,23975193248014,p0895,true⟩)
      3246640922657156441955 3246642608410186861242 23975965383536 23975974430403 = true := by decide +kernel

end Psi094.Range32.Chunks.C0895
