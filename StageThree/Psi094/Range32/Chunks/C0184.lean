import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0184
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1459617792,1461714944]. -/
theorem ok :
    finalOK (runWide bank 696 ⟨1604862252106876955142,1604863316239933309748,23201277475953,23201283606467,p0184,true⟩)
      1607168259171390672839 1607169324067584418778 23202856097764 23202862232374 = true := by decide +kernel

end Psi094.Range32.Chunks.C0184
