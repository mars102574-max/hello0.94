import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0101

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (312475648, 314572800]. -/
theorem ok :
    checkFast (trim 314572800 ps) 1192 8
      343575448995032497352 343575971128582732390 21506487701031 21506491591033 p0101
      345882252964282815281 345882776285498044808 21513842319179 21513846213277 = true := by decide +kernel

end Psi094.Billion.Chunks.C0101
