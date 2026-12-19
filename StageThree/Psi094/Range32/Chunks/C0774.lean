import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0774
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2696937472,2699034624]. -/
theorem ok :
    finalOK (runWide bank 1286 ⟨2965326028942454782161,2965327592788449680713,23876312927527,23876321474682,p0774,true⟩)
      2967635888577145491059 2967637453395421570508 23877167578755 23877176130006 = true := by decide +kernel

end Psi094.Range32.Chunks.C0774
