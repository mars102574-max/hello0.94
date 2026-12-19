import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0854
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2864709632,2866806784]. -/
theorem ok :
    finalOK (runWide bank 1366 ⟨3149791046756679803362,3149792689527617432993,23942668422684,23942677297519,p0854,true⟩)
      3152098931209337888091 3152100574955933195823 23943473039277 23943481918208 = true := by decide +kernel

end Psi094.Range32.Chunks.C0854
