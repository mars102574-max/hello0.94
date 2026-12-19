import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0224

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (570425344, 572522496]. -/
theorem ok :
    checkFast (trim 572522496 ps) 2176 8
      627183686446363399368 627184332835291707668 22168234854910 22168239248720 p0224
      629489614484727440274 629490261813822479628 22172269762001 22172274159907 = true := by decide +kernel

end Psi094.Billion.Chunks.C0224
