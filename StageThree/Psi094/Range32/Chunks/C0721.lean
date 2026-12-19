import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0721
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2585788416,2587885568]. -/
theorem ok :
    finalOK (runWide bank 1233 ⟨2843130601962846455930,2843132115079668483986,23830038557265,23830046887332,p0721,true⟩)
      2845434437869929039630 2845435951927522868304 23830929930564 23830938264727 = true := by decide +kernel

end Psi094.Range32.Chunks.C0721
