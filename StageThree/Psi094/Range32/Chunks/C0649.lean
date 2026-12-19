import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0649
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2434793472,2436890624]. -/
theorem ok :
    finalOK (runWide bank 1161 ⟨2677074225179236603159,2677075671889081718609,23763882725625,23763890760780,p0649,true⟩)
      2679379284555457208120 2679380732152628556316 23764829354281 23764837393532 = true := by decide +kernel

end Psi094.Range32.Chunks.C0649
