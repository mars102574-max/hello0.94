import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0127

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (367001600, 369098752]. -/
theorem ok :
    checkFast (trim 369098752 ps) 1400 8
      403519373940091340486 403519925484933602003 21683332732667 21683336729165 p0127
      405823115997313804887 405823668618010509973 21689597770988 21689601771582 = true := by decide +kernel

end Psi094.Billion.Chunks.C0127
