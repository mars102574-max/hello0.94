import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0566
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2260729856,2262827008]. -/
theorem ok :
    finalOK (runWide bank 1078 ⟨2485688229971851409694,2485689603038355943054,23682327473927,23682335169114,p0566,true⟩)
      2488002872048419908135 2488004245987374492697 23683346954172 23683354653455 = true := by decide +kernel

end Psi094.Range32.Chunks.C0566
