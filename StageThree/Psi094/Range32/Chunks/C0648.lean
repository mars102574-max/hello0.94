import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0648
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2432696320,2434793472]. -/
theorem ok :
    finalOK (runWide bank 1160 ⟨2674770588513071936589,2674772034300631407693,23762935281252,23762943312311,p0648,true⟩)
      2677074225179236603159 2677075671889081718609 23763882725625 23763890760780 = true := by decide +kernel

end Psi094.Range32.Chunks.C0648
