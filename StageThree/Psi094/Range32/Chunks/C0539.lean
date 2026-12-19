import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0539
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2204106752,2206203904]. -/
theorem ok :
    finalOK (runWide bank 1051 ⟨2423424103291978293660,2423425453033309557438,23654437999332,23654445583927,p0539,true⟩)
      2425731419985968256713 2425732770576567774795 23655483657467 23655491246158 = true := by decide +kernel

end Psi094.Range32.Chunks.C0539
