import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0538
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2202009600,2204106752]. -/
theorem ok :
    finalOK (runWide bank 1050 ⟨2421128920614237163430,2421130269509578088585,23653391345804,23653398926303,p0538,true⟩)
      2423424103291978293660 2423425453033309557438 23654437999332 23654445583927 = true := by decide +kernel

end Psi094.Range32.Chunks.C0538
