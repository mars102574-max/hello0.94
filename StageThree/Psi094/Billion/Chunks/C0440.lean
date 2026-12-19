import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0440

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (1023410176, 1025507328]. -/
theorem ok :
    checkFast (trim 1025507328 ps) 3904 8
      1125257096890141981403 1125257982708523862565 22810913626091 22810918904637 p0440
      1127565618000462323727 1127566505256377973811 22813164415969 22813169698611 = true := by decide +kernel

end Psi094.Billion.Chunks.C0440
