import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0065

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (236978176, 239075328]. -/
theorem ok :
    checkFast (trim 239075328 ps) 904 8
      260558073739596894087 260558526886206265723 21202408501989 21202412244535 p0065
      262866987828201491028 262867443587935650799 21212095889867 21212099636509 = true := by decide +kernel

end Psi094.Billion.Chunks.C0065
