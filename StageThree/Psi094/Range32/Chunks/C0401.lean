import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0401
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1914699776,1916796928]. -/
theorem ok :
    finalOK (runWide bank 913 ⟨2105224996803549784685,2105226231286669055792,23499669379726,23499676399073,p0401,true⟩)
      2107531912585068495948 2107533147883307993739 23500873003139 23500880026582 = true := by decide +kernel

end Psi094.Range32.Chunks.C0401
