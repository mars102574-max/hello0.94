import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0896
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2952790016,2954887168]. -/
theorem ok :
    finalOK (runWide bank 1408 ⟨3246640922657156441955,3246642608410186861242,23975965383536,23975974430403,p0896,true⟩)
      3248940339024367909259 3248942025770023089578 23976746007215 23976755058178 = true := by decide +kernel

end Psi094.Range32.Chunks.C0896
