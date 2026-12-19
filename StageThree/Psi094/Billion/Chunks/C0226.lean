import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0226

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (574619648, 576716800]. -/
theorem ok :
    checkFast (trim 576716800 ps) 2192 8
      631793643713361641885 631794291945099384109 22176289916478 22176294318480 p0226
      634102193131618635781 634102842292815097852 22180295426168 22180299832266 = true := by decide +kernel

end Psi094.Billion.Chunks.C0226
