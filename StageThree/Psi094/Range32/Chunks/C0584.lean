import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0584
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2298478592,2300575744]. -/
theorem ok :
    finalOK (runWide bank 1096 ⟨2527220987454404829247,2527222376265077910745,23700535036333,23700542805248,p0584,true⟩)
      2529530120127616054632 2529531509828823086961 23701537780870 23701545553881 = true := by decide +kernel

end Psi094.Range32.Chunks.C0584
