import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0353

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (840957952, 843055104]. -/
theorem ok :
    checkFast (trim 843055104 ps) 3208 8
      924650540304536716458 924651315099356695967 22595020323171 22595025245365 p0353
      926957315253119249493 926958091407444913227 22597758831953 22597763758243 = true := by decide +kernel

end Psi094.Billion.Chunks.C0353
