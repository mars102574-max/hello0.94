import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0126

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (364904448, 367001600]. -/
theorem ok :
    checkFast (trim 367001600 ps) 1392 8
      401208266842478404645 401208817304713158687 21677031791530 21677035783932 p0126
      403519373940091340486 403519925484933602003 21683332732667 21683336729165 = true := by decide +kernel

end Psi094.Billion.Chunks.C0126
