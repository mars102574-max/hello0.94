import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0125

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (362807296, 364904448]. -/
theorem ok :
    checkFast (trim 364904448 ps) 1384 8
      398902385270101026847 398902934648212493280 21670694533312 21670698521618 p0125
      401208266842478404645 401208817304713158687 21677031791530 21677035783932 = true := by decide +kernel

end Psi094.Billion.Chunks.C0125
