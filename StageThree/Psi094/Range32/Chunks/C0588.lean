import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0588
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2306867200,2308964352]. -/
theorem ok :
    finalOK (runWide bank 1100 ⟨2536441152220927241270,2536442544554187017741,23704540539141,23704548324440,p0588,true⟩)
      2538743942755319283920 2538745335952846486633 23705539638982 23705547428377 = true := by decide +kernel

end Psi094.Range32.Chunks.C0588
