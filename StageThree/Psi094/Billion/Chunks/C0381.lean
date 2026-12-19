import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0381

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (899678208, 901775360]. -/
theorem ok :
    checkFast (trim 901775360 ps) 3432 8
      989191065317482694324 989191872715345712086 22669232341959 22669237378841 p0381
      991500884353173651790 991501692914535285665 22671792321928 22671797362906 = true := by decide +kernel

end Psi094.Billion.Chunks.C0381
