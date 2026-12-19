import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0223

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (568328192, 570425344]. -/
theorem ok :
    checkFast (trim 570425344 ps) 2168 8
      624880654283543618883 624881299716991892209 22164185086192 22164189475906 p0223
      627183686446363399368 627184332835291707668 22168234854910 22168239248720 = true := by decide +kernel

end Psi094.Billion.Chunks.C0223
