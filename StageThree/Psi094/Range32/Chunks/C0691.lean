import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0691
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2522873856,2524971008]. -/
theorem ok :
    finalOK (runWide bank 1203 ⟨2773923816462748624071,2773925301752542321929,23802955686786,23802963893973,p0691,true⟩)
      2776226427612612491167 2776227913804995217641 23803869279684 23803877490967 = true := by decide +kernel

end Psi094.Range32.Chunks.C0691
