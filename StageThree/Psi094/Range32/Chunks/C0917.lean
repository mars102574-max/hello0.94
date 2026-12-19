import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0917
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2996830208,2998927360]. -/
theorem ok :
    finalOK (runWide bank 1429 ⟨3295051350091179409736,3295053057972713375359,23992243210523,23992252343406,p0917,true⟩)
      3297350479573442110567 3297352188457996326496 23993012366444 23993021503423 = true := by decide +kernel

end Psi094.Range32.Chunks.C0917
