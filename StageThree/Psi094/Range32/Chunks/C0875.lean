import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0875
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2908749824,2910846976]. -/
theorem ok :
    finalOK (runWide bank 1387 ⟨3198210567252742214599,3198212231530257358943,23959442942294,23959451903145,p0875,true⟩)
      3200518786173661703615 3200520451485079921413 23960235380859 23960244345806 = true := by decide +kernel

end Psi094.Range32.Chunks.C0875
