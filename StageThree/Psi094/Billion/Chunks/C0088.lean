import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0088

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (285212672, 287309824]. -/
theorem ok :
    checkFast (trim 287309824 ps) 1088 8
      313590932634458116201 313591438822694103034 21406111749507 21406115586261 p0088
      315898631868195650024 315899139319886049383 21414166813516 21414170654366 = true := by decide +kernel

end Psi094.Billion.Chunks.C0088
