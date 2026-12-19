import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0114
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1312817152,1314914304]. -/
theorem ok :
    finalOK (runWide bank 626 ⟨1443456942357127395978,1443457953344440801078,23084730189563,23084736033357,p0114,true⟩)
      1445762040370049431506 1445763052112262789256 23086485194303 23086491042193 = true := by decide +kernel

end Psi094.Range32.Chunks.C0114
