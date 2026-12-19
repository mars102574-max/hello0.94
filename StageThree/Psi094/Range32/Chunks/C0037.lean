import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0037
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1151336448,1153433600]. -/
theorem ok :
    finalOK (runWide bank 549 ⟨1265897325264545774173,1265898278241799375074,22940417322535,22940422850937,p0037,true⟩)
      1268211047430629496423 1268212001162709749378 22942418252360 22942423784858 = true := by decide +kernel

end Psi094.Range32.Chunks.C0037
