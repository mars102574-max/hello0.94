import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0460

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (1065353216, 1067450368]. -/
theorem ok :
    checkFast (trim 1067450368 ps) 4064 8
      1171368547627308624926 1171369467297684806440 22855076607155 22855081967621 p0460
      1173679990641052782311 1173680911601365818265 22857238870070 22857244234632 = true := by decide +kernel

end Psi094.Billion.Chunks.C0460
