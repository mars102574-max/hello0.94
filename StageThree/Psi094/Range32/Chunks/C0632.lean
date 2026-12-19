import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0632
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2399141888,2401239040]. -/
theorem ok :
    finalOK (runWide bank 1144 ⟨2637877797249011574498,2637879228585468738115,23747664075421,23747672040944,p0632,true⟩)
      2640182127053124298277 2640183559286735418290 23748624764997 23748632734616 = true := by decide +kernel

end Psi094.Range32.Chunks.C0632
