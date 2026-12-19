import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0367
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1843396608,1845493760]. -/
theorem ok :
    finalOK (runWide bank 879 ⟨2026841859165937436270,2026843066239333990015,23457941897032,23457948777115,p0367,true⟩)
      2029149959276284243286 2029151167154596130096 23459192050648 23459198934827 = true := by decide +kernel

end Psi094.Range32.Chunks.C0367
