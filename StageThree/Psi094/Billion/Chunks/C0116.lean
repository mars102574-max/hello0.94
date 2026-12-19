import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0116

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (343932928, 346030080]. -/
theorem ok :
    checkFast (trim 346030080 ps) 1312 8
      378157379506455686656 378157918953103490751 21611952959691 21611956911133 p0116
      380463846605293753166 380464387175735215902 21618636939365 21618640894903 = true := by decide +kernel

end Psi094.Billion.Chunks.C0116
