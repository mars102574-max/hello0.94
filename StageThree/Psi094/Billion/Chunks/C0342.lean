import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0342

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (817889280, 819986432]. -/
theorem ok :
    checkFast (trim 819986432 ps) 3120 8
      899287123232746187297 899287885524868680635 22564437774279 22564442651417 p0342
      901589832189980857185 901590595773286333857 22567253424483 22567258305717 = true := by decide +kernel

end Psi094.Billion.Chunks.C0342
