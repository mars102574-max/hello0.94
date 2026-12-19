import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0652
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2441084928,2443182080]. -/
theorem ok :
    finalOK (runWide bank 1164 ⟨2683998044001642352728,2683999493414034961929,23766720170077,23766728217520,p0652,true⟩)
      2686303592306065463654 2686305042643628887866 23767664360010 23767672411549 = true := by decide +kernel

end Psi094.Range32.Chunks.C0652
