import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0131

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (375390208, 377487360]. -/
theorem ok :
    checkFast (trim 377487360 ps) 1432 8
      412741547622693521953 412742103460676878024 21708181502816 21708185515698 p0131
      415050147659487983284 415050704563581734673 21714306929343 21714310946321 = true := by decide +kernel

end Psi094.Billion.Chunks.C0131
