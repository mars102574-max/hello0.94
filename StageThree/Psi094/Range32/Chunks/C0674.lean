import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0674
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2487222272,2489319424]. -/
theorem ok :
    finalOK (runWide bank 1186 ⟨2734724830635061207124,2734726300233165963289,23787307324416,23787315461971,p0674,true⟩)
      2737032101611051693076 2737033572127340434062 23788234007189 23788242148840 = true := by decide +kernel

end Psi094.Range32.Chunks.C0674
