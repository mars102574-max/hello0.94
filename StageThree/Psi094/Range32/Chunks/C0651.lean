import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0651
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2438987776,2441084928]. -/
theorem ok :
    finalOK (runWide bank 1163 ⟨2681687037938395261229,2681688486442315661159,23765775168633,23765783211980,p0651,true⟩)
      2683998044001642352728 2683999493414034961929 23766720170077 23766728217520 = true := by decide +kernel

end Psi094.Range32.Chunks.C0651
