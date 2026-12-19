import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0475
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2069889024,2071986176]. -/
theorem ok :
    finalOK (runWide bank 987 ⟨2275860782726810206827,2275862078271887526203,23585358748169,23585366070620,p0475,true⟩)
      2278163334041749984275 2278164630420545672501 23586472175752 23586479502299 = true := by decide +kernel

end Psi094.Range32.Chunks.C0475
