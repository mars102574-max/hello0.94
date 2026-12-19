import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0043
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1163919360,1166016512]. -/
theorem ok :
    finalOK (runWide bank 555 ⟨1279744060469793451103,1279745017981460861989,22952368642617,22952374195595,p0043,true⟩)
      1282052181168992334040 1282053139433614347030 22954347960180 22954353517254 = true := by decide +kernel

end Psi094.Range32.Chunks.C0043
