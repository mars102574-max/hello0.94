import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0835
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2824863744,2826960896]. -/
theorem ok :
    finalOK (runWide bank 1347 ⟨3105978951990384343915,3105980575818593614298,23927267756226,23927276553237,p0835,true⟩)
      3108282313747658935949 3108283938540833035375 23928083718102 23928092519209 = true := by decide +kernel

end Psi094.Range32.Chunks.C0835
