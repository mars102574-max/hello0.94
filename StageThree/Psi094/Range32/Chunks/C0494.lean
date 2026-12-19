import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0494
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2109734912,2111832064]. -/
theorem ok :
    finalOK (runWide bank 1006 ⟨2319681336757393468766,2319682648230117264655,23606323440204,23606330840479,p0494,true⟩)
      2321991705570548803158 2321993017893706595324 23607415849223 23607423253594 = true := by decide +kernel

end Psi094.Range32.Chunks.C0494
