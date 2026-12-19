import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0083
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1247805440,1249902592]. -/
theorem ok :
    finalOK (runWide bank 595 ⟨1371960086111390691266,1371961073718413401315,23028887197788,23028892914606,p0083,true⟩)
      1374271968032287471506 1374272956394433310611 23030733563286 23030739284200 = true := by decide +kernel

end Psi094.Range32.Chunks.C0083
