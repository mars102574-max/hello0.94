import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0341
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1788870656,1790967808]. -/
theorem ok :
    finalOK (runWide bank 853 ⟨1966883775706522057513,1966884961998871824274,23424928723314,23424935496901,p0341,true⟩)
      1969192857819166039246 1969194044907337199586 23426216960221 23426223737904 = true := by decide +kernel

end Psi094.Range32.Chunks.C0341
