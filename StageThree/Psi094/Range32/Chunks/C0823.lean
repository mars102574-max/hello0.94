import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0823
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2799697920,2801795072]. -/
theorem ok :
    finalOK (runWide bank 1335 ⟨3078296241880201576538,3078297853664343403569,23917428687491,23917437435350,p0823,true⟩)
      3080601957571365908105 3080603570315826242834 23918251981131 23918260733086 = true := by decide +kernel

end Psi094.Range32.Chunks.C0823
