import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0460
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2038431744,2040528896]. -/
theorem ok :
    finalOK (runWide bank 972 ⟨2241279809585239441711,2241281092655901204893,23568520598740,23568527859751,p0460,true⟩)
      2243586315586760264697 2243587599481864920194 23569651200063 23569658465170 = true := by decide +kernel

end Psi094.Range32.Chunks.C0460
