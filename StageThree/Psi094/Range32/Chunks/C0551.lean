import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0551
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2229272576,2231369728]. -/
theorem ok :
    finalOK (runWide bank 1063 ⟨2451094802247618416054,2451096162288052885253,23666920738104,23666928371851,p0551,true⟩)
      2453403181981197829497 2453404542885699099815 23667954597521 23667962235364 = true := by decide +kernel

end Psi094.Range32.Chunks.C0551
