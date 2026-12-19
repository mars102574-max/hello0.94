import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0137
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1361051648,1363148800]. -/
theorem ok :
    finalOK (runWide bank 649 ⟨1496499526379315647833,1496500554777051112225,23124403096056,23124409034058,p0137,true⟩)
      1498805946162463442699 1498806975317782456363 23126095952625 23126101894723 = true := by decide +kernel

end Psi094.Range32.Chunks.C0137
