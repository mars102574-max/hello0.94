import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0948
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (3061841920,3063939072]. -/
theorem ok :
    finalOK (runWide bank 1460 ⟨3366517283592093799331,3366519024016533241840,24015840348285,24015849608144,p0948,true⟩)
      3368830621625344960006 3368832363260394621371 24016593178343 24016602442298 = true := by decide +kernel

end Psi094.Range32.Chunks.C0948
