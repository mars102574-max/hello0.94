import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0853
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2862612480,2864709632]. -/
theorem ok :
    finalOK (runWide bank 1365 ⟨3147488076162396379017,3147489717960136916235,23941863216835,23941872087574,p0853,true⟩)
      3149791046756679803362 3149792689527617432993 23942668422684 23942677297519 = true := by decide +kernel

end Psi094.Range32.Chunks.C0853
