import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0692
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2524971008,2527068160]. -/
theorem ok :
    finalOK (runWide bank 1204 ⟨2776226427612612491167,2776227913804995217641,23803869279684,23803877490967,p0692,true⟩)
      2778533733309298810816 2778535220428840906954 23804782114096 23804790329475 = true := by decide +kernel

end Psi094.Range32.Chunks.C0692
