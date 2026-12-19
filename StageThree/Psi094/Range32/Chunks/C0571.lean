import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0571
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2271215616,2273312768]. -/
theorem ok :
    finalOK (runWide bank 1083 ⟨2497236180511620353577,2497237557946778616046,23687415448561,23687423164228,p0571,true⟩)
      2499546451757267342294 2499547830053500244368 23688430224218 23688437943981 = true := by decide +kernel

end Psi094.Range32.Chunks.C0571
