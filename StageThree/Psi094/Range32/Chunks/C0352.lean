import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0352
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1811939328,1814036480]. -/
theorem ok :
    finalOK (runWide bank 864 ⟨1992258833813960131144,1992260028880759050096,23439016988988,23439023807631,p0352,true⟩)
      1994564193847541596160 1994565389716144779577 23440288834169 23440295656908 = true := by decide +kernel

end Psi094.Range32.Chunks.C0352
