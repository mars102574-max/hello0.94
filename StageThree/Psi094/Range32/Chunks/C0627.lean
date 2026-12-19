import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0627
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2388656128,2390753280]. -/
theorem ok :
    finalOK (runWide bank 1139 ⟨2626353464707898386434,2626354891629412307287,23742847995994,23742855941037,p0627,true⟩)
      2628659915484045694295 2628661343301256281602 23743812900997 23743820850136 = true := by decide +kernel

end Psi094.Range32.Chunks.C0627
