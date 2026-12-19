import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0353
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1814036480,1816133632]. -/
theorem ok :
    finalOK (runWide bank 865 ⟨1994564193847541596160,1994565389716144779577,23440288834169,23440295656908,p0353,true⟩)
      1996872644343224562621 1996873841008337402012 23441559209842 23441566036677 = true := by decide +kernel

end Psi094.Range32.Chunks.C0353
