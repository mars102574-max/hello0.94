import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0413

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (966787072, 968884224]. -/
theorem ok :
    checkFast (trim 968884224 ps) 3688 8
      1062993463786420406388 1062994312520660621649 22748332383782 22748337551736 p0413
      1065298286075350347832 1065299135929041633435 22750714856361 22750720028411 = true := by decide +kernel

end Psi094.Billion.Chunks.C0413
