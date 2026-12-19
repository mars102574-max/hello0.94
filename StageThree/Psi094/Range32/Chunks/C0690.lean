import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0690
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2520776704,2522873856]. -/
theorem ok :
    finalOK (runWide bank 1202 ⟨2771617465474365877633,2771618949835113252623,23802041334138,23802049537229,p0690,true⟩)
      2773923816462748624071 2773925301752542321929 23802955686786 23802963893973 = true := by decide +kernel

end Psi094.Range32.Chunks.C0690
