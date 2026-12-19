import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0787
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2724200448,2726297600]. -/
theorem ok :
    finalOK (runWide bank 1299 ⟨2995299110157889640147,2995300686601651871172,23887371909368,23887380509771,p0787,true⟩)
      2997611532314500430785 2997613109704993207549 23888218010766 23888226615265 = true := by decide +kernel

end Psi094.Range32.Chunks.C0787
