import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0534
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2193620992,2195718144]. -/
theorem ok :
    finalOK (runWide bank 1046 ⟨2411904999277877023861,2411906344754290127225,23649194739735,23649202303850,p0534,true⟩)
      2414214240649633552690 2414215586974397777760 23650245393863 23650252962074 = true := by decide +kernel

end Psi094.Range32.Chunks.C0534
