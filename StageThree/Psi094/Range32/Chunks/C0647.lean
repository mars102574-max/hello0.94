import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0647
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2430599168,2432696320]. -/
theorem ok :
    finalOK (runWide bank 1159 ⟨2672466639682084606068,2672468084583549897169,23761987019767,23761995046730,p0647,true⟩)
      2674770588513071936589 2674772034300631407693 23762935281252 23762943312311 = true := by decide +kernel

end Psi094.Range32.Chunks.C0647
