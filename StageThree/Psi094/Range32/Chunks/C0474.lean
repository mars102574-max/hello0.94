import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0474
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2067791872,2069889024]. -/
theorem ok :
    finalOK (runWide bank 986 ⟨2273554590136275271058,2273555884846644373708,23584244191917,23584251510272,p0474,true⟩)
      2275860782726810206827 2275862078271887526203 23585358748169 23585366070620 = true := by decide +kernel

end Psi094.Range32.Chunks.C0474
