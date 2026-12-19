import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0288

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (704643072, 706740224]. -/
theorem ok :
    checkFast (trim 706740224 ps) 2688 8
      774772753904047289531 774773460674979133082 22400571531561 22400576187515 p0288
      777074955883554662765 777075663585506632199 22403839025752 22403843685802 = true := by decide +kernel

end Psi094.Billion.Chunks.C0288
