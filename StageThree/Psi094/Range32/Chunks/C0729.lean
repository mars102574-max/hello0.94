import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0729
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2602565632,2604662784]. -/
theorem ok :
    finalOK (runWide bank 1241 ⟨2861578278484182485562,2861579799126094894702,23837149391396,23837157754231,p0729,true⟩)
      2863883409468685407649 2863884931029648364765 23838035020834 23838043387765 = true := by decide +kernel

end Psi094.Range32.Chunks.C0729
