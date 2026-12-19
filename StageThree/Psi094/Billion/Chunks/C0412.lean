import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0412

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (964689920, 966787072]. -/
theorem ok :
    checkFast (trim 966787072 ps) 3680 8
      1060689804570403686698 1060690651656517979737 22745944737523 22745949901381 p0412
      1062993463786420406388 1062994312520660621649 22748332383782 22748337551736 = true := by decide +kernel

end Psi094.Billion.Chunks.C0412
