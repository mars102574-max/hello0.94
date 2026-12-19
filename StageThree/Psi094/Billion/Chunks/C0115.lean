import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0115

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (341835776, 343932928]. -/
theorem ok :
    checkFast (trim 343932928 ps) 1304 8
      375851558993260396720 375852097317175368162 21605228098877 21605232046223 p0115
      378157379506455686656 378157918953103490751 21611952959691 21611956911133 = true := by decide +kernel

end Psi094.Billion.Chunks.C0115
