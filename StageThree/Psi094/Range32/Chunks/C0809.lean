import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0809
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2770337792,2772434944]. -/
theorem ok :
    finalOK (runWide bank 1321 ⟨3046005536350477270366,3046007134306987830719,23905837374709,23905846065224,p0809,true⟩)
      3048320295094265659453 3048321894008287163431 23906669390358 23906678084969 = true := by decide +kernel

end Psi094.Range32.Chunks.C0809
