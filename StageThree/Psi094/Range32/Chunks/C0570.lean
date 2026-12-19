import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0570
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2269118464,2271215616]. -/
theorem ok :
    finalOK (runWide bank 1082 ⟨2494922313114747607832,2494923689664434224575,23686399735465,23686407447036,p0570,true⟩)
      2497236180511620353577 2497237557946778616046 23687415448561 23687423164228 = true := by decide +kernel

end Psi094.Range32.Chunks.C0570
