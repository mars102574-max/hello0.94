import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0263

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (652214272, 654311424]. -/
theorem ok :
    checkFast (trim 654311424 ps) 2488 8
      717119484943497344493 717120167622882760992 22315559270152 22315563823706 p0263
      719428703232178586075 719429386847984340787 22319089003384 22319093561034 = true := by decide +kernel

end Psi094.Billion.Chunks.C0263
