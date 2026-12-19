import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0413
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1939865600,1941962752]. -/
theorem ok :
    finalOK (runWide bank 925 ⟨2132887332561367401656,2132888576811376511602,23514026622139,23514033690638,p0413,true⟩)
      2135191929938384475908 2135193175002795470016 23515214639366 23515221711961 = true := by decide +kernel

end Psi094.Range32.Chunks.C0413
