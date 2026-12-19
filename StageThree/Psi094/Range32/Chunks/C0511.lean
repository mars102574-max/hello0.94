import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0511
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2145386496,2147483648]. -/
theorem ok :
    finalOK (runWide bank 1023 ⟨2358869577605918557121,2358870903448698201936,23624748378559,23624755848466,p0511,true⟩)
      2361178571930409845714 2361179898622117176330 23625822643136 23625830117139 = true := by decide +kernel

end Psi094.Range32.Chunks.C0511
