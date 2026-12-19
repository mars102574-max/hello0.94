import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0626
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2386558976,2388656128]. -/
theorem ok :
    finalOK (runWide bank 1138 ⟨2624049149572428305063,2624050575567504710508,23741882243461,23741890184408,p0626,true⟩)
      2626353464707898386434 2626354891629412307287 23742847995994 23742855941037 = true := by decide +kernel

end Psi094.Range32.Chunks.C0626
