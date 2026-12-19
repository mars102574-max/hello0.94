import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0228
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1551892480,1553989632]. -/
theorem ok :
    finalOK (runWide bank 740 ⟨1706340868615714611144,1706341966510289410261,23268678021303,23268684332042,p0228,true⟩)
      1708645041558230052023 1708646140222869130549 23270162843213 23270169158048 = true := by decide +kernel

end Psi094.Range32.Chunks.C0228
