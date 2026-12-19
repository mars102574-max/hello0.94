import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0488
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2097152000,2099249152]. -/
theorem ok :
    finalOK (runWide bank 1000 ⟨2305842132161296079265,2305843438597804049065,23599746094999,23599753470698,p0488,true⟩)
      2308143361519429692908 2308144668786885793685 23600845055211 23600852435006 = true := by decide +kernel

end Psi094.Range32.Chunks.C0488
