import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0521
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2166358016,2168455168]. -/
theorem ok :
    finalOK (runWide bank 1033 ⟨2381932767911743045283,2381934102243906253072,23635444081165,23635451592032,p0521,true⟩)
      2384238150079769127885 2384239485263269468008 23636507951105 23636515466068 = true := by decide +kernel

end Psi094.Range32.Chunks.C0521
