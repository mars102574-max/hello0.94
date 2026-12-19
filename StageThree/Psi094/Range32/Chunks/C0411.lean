import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0411
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1935671296,1937768448]. -/
theorem ok :
    finalOK (runWide bank 923 ⟨2128281050366908136058,2128282292982390187428,23511646729770,23511653790077,p0411,true⟩)
      2130582851693430219536 2130584095121727259562 23512837319866 23512844384269 = true := by decide +kernel

end Psi094.Range32.Chunks.C0411
