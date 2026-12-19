import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0338
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1782579200,1784676352]. -/
theorem ok :
    finalOK (runWide bank 850 ⟨1959966701001479125204,1959967884907216326678,23421054931592,23421061692891,p0338,true⟩)
      1962273340283916621401 1962274524987681617666 23422347712554 23422354477949 = true := by decide +kernel

end Psi094.Range32.Chunks.C0338
