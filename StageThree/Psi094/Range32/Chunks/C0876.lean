import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0876
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2910846976,2912944128]. -/
theorem ok :
    finalOK (runWide bank 1388 ⟨3200518786173661703615,3200520451485079921413,23960235380859,23960244345806,p0876,true⟩)
      3202822157600672555020 3202823823896514229620 23961027248707 23961036217750 = true := by decide +kernel

end Psi094.Range32.Chunks.C0876
