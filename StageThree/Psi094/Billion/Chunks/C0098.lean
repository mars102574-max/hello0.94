import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0098

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (306184192, 308281344]. -/
theorem ok :
    checkFast (trim 308281344 ps) 1168 8
      336653750372222469259 336654268907940592998 21484123987829 21484127865543 p0098
      338963031425841642404 338963551166190620485 21491629213691 21491633095501 = true := by decide +kernel

end Psi094.Billion.Chunks.C0098
