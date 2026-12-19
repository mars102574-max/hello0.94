import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0587
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2304770048,2306867200]. -/
theorem ok :
    finalOK (runWide bank 1099 ⟨2534137384194083066067,2534138775635320916509,23703540530614,23703548311817,p0587,true⟩)
      2536441152220927241270 2536442544554187017741 23704540539141 23704548324440 = true := by decide +kernel

end Psi094.Range32.Chunks.C0587
