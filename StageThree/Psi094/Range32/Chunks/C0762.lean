import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0762
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2671771648,2673868800]. -/
theorem ok :
    finalOK (runWide bank 1274 ⟨2937648761043943848688,2937650313313695907815,23866004957297,23866013455300,p0762,true⟩)
      2939956776700356931675 2939958329904149023600 23866867655485 23866876157584 = true := by decide +kernel

end Psi094.Range32.Chunks.C0762
