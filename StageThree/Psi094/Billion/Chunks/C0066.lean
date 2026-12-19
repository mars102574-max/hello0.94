import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0066

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (239075328, 241172480]. -/
theorem ok :
    checkFast (trim 241172480 ps) 912 8
      262866987828201491028 262867443587935650799 21212095889867 21212099636509 p0066
      265176510673465769974 265176968903553522160 21221698670494 21221702421232 = true := by decide +kernel

end Psi094.Billion.Chunks.C0066
