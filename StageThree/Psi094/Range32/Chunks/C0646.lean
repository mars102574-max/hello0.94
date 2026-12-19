import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0646
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2428502016,2430599168]. -/
theorem ok :
    finalOK (runWide bank 1158 ⟨2670161618534703023987,2670163062549998298590,23761037939752,23761045962619,p0646,true⟩)
      2672466639682084606068 2672468084583549897169 23761987019767 23761995046730 = true := by decide +kernel

end Psi094.Range32.Chunks.C0646
