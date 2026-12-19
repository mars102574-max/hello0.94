import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0342
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1790967808,1793064960]. -/
theorem ok :
    finalOK (runWide bank 854 ⟨1969192857819166039246,1969194044907337199586,23426216960221,23426223737904,p0342,true⟩)
      1971502242619945589965 1971503430506291982626 23427503689525 23427510471304 = true := by decide +kernel

end Psi094.Range32.Chunks.C0342
