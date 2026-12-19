import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0682
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2503999488,2506096640]. -/
theorem ok :
    finalOK (runWide bank 1194 ⟨2753153783973365739119,2753155260898828705325,23794699009628,23794707179951,p0682,true⟩)
      2755466851829748246488 2755468329700800915400 23795619486053 23795627660472 = true := by decide +kernel

end Psi094.Range32.Chunks.C0682
