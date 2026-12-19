import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0503
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2128609280,2130706432]. -/
theorem ok :
    finalOK (runWide bank 1015 ⟨2340434264327066029169,2340435583388188913161,23616116267090,23616123704229,p0503,true⟩)
      2342736451599854840981 2342737771512137674250 23617198994458 23617206435693 = true := by decide +kernel

end Psi094.Range32.Chunks.C0503
