import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0227

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (576716800, 578813952]. -/
theorem ok :
    checkFast (trim 578813952 ps) 2200 8
      634102193131618635781 634102842292815097852 22180295426168 22180299832266 p0227
      636406256338814925424 636406906427965040727 22184286396711 22184290806905 = true := by decide +kernel

end Psi094.Billion.Chunks.C0227
