import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0897
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2954887168,2956984320]. -/
theorem ok :
    finalOK (runWide bank 1409 ⟨3248940339024367909259,3248942025770023089578,23976746007215,23976755058178,p0897,true⟩)
      3251239266735218492446 3251240954629529786777 23977526077059 23977535132118 = true := by decide +kernel

end Psi094.Range32.Chunks.C0897
