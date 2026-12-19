import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0412
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1937768448,1939865600]. -/
theorem ok :
    finalOK (runWide bank 924 ⟨2130582851693430219536,2130584095121727259562,23512837319866,23512844384269,p0412,true⟩)
      2132887332561367401656 2132888576811376511602 23514026622139 23514033690638 = true := by decide +kernel

end Psi094.Range32.Chunks.C0412
