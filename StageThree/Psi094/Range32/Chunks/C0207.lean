import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0207
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1507852288,1509949440]. -/
theorem ok :
    finalOK (runWide bank 719 ⟨1657915110791844420316,1657916192545877913735,23237024407511,23237030632233,p0207,true⟩)
      1660218544727401521261 1660219627247549465967 23238552565919 23238558794737 = true := by decide +kernel

end Psi094.Range32.Chunks.C0207
