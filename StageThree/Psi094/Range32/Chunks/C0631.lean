import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0631
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2397044736,2399141888]. -/
theorem ok :
    finalOK (runWide bank 1143 ⟨2635572503880552439581,2635573934336352135995,23746702545696,23746710507123,p0631,true⟩)
      2637877797249011574498 2637879228585468738115 23747664075421 23747672040944 = true := by decide +kernel

end Psi094.Range32.Chunks.C0631
