import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0931
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (3026190336,3028287488]. -/
theorem ok :
    finalOK (runWide bank 1443 ⟨3327314878959729846867,3327316601475671984637,24002962735934,24002971926161,p0931,true⟩)
      3329616691594470678481 3329618415121702157721 24003724432061 24003733626384 = true := by decide +kernel

end Psi094.Range32.Chunks.C0931
