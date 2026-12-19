import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0358

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (851443712, 853540864]. -/
theorem ok :
    checkFast (trim 853540864 ps) 3248 8
      936178159172146335224 936178940059617392880 22608645165247 22608650107921 p0358
      938483587466218792683 938484369539106391898 22611349989877 22611354936647 = true := by decide +kernel

end Psi094.Billion.Chunks.C0358
