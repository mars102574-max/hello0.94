import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0550
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2227175424,2229272576]. -/
theorem ok :
    finalOK (runWide bank 1062 ⟨2448787079477727238884,2448788438665089975087,23665885905637,23665893535288,p0550,true⟩)
      2451094802247618416054 2451096162288052885253 23666920738104 23666928371851 = true := by decide +kernel

end Psi094.Range32.Chunks.C0550
