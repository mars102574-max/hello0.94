import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0066
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1212153856,1214251008]. -/
theorem ok :
    finalOK (runWide bank 578 ⟨1332770935454386057944,1332771910266399501256,22997015098377,22997020745563,p0066,true⟩)
      1335077182800504566144 1335078158365156380469 22998915721984 22998921373266 = true := by decide +kernel

end Psi094.Range32.Chunks.C0066
