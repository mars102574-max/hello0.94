import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0352

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (838860800, 840957952]. -/
theorem ok :
    checkFast (trim 840957952 ps) 3200 8
      922343356096868582215 922344130019493659627 22592274976643 22592279894741 p0352
      924650540304536716458 924651315099356695967 22595020323171 22595025245365 = true := by decide +kernel

end Psi094.Billion.Chunks.C0352
