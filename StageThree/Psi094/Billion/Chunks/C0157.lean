import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0157

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (429916160, 432013312]. -/
theorem ok :
    checkFast (trim 432013312 ps) 1640 8
      472698778844100594901 472699361511617155123 21857301805337 21857305924715 p0157
      475003771161800081291 475004354824567918306 21862652235308 21862656358782 = true := by decide +kernel

end Psi094.Billion.Chunks.C0157
