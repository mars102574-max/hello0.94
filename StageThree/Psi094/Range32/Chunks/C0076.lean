import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0076
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1233125376,1235222528]. -/
theorem ok :
    finalOK (runWide bank 588 ⟨1355822137190890808610,1355823119528093672374,23015875088408,23015880776554,p0076,true⟩)
      1358129238551494172868 1358130221641951185669 23017743415843 23017749108085 = true := by decide +kernel

end Psi094.Range32.Chunks.C0076
