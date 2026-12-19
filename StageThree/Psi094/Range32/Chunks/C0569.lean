import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0569
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2267021312,2269118464]. -/
theorem ok :
    finalOK (runWide bank 1081 ⟨2492616633792750294358,2492618009472085555980,23685383083191,23685390790666,p0569,true⟩)
      2494922313114747607832 2494923689664434224575 23686399735465 23686407447036 = true := by decide +kernel

end Psi094.Range32.Chunks.C0569
