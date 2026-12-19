import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0761
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2669674496,2671771648]. -/
theorem ok :
    finalOK (runWide bank 1273 ⟨2935341521084605240064,2935343072360034665738,23865141581682,23865150075589,p0761,true⟩)
      2937648761043943848688 2937650313313695907815 23866004957297 23866013455300 = true := by decide +kernel

end Psi094.Range32.Chunks.C0761
