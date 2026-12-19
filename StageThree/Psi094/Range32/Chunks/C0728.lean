import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0728
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2600468480,2602565632]. -/
theorem ok :
    finalOK (runWide bank 1240 ⟨2859276856421109037834,2859278376145876072747,23836263048028,23836271406767,p0728,true⟩)
      2861578278484182485562 2861579799126094894702 23837149391396 23837157754231 = true := by decide +kernel

end Psi094.Range32.Chunks.C0728
