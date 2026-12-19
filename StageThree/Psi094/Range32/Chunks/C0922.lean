import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0922
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (3007315968,3009413120]. -/
theorem ok :
    finalOK (runWide bank 1434 ⟨3306565549634533964954,3306567262712112486572,23996083620782,23996092774145,p0922,true⟩)
      3308869462347582155421 3308871176432734921883 23996850095771 23996859253230 = true := by decide +kernel

end Psi094.Range32.Chunks.C0922
