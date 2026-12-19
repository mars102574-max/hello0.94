import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0394

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (926941184, 929038336]. -/
theorem ok :
    checkFast (trim 929038336 ps) 3536 8
      1019183435867978269269 1019184259426794265125 22702055998967 22702061089097 p0394
      1021482360160316302011 1021483184929936883828 22704540770196 22704545864422 = true := by decide +kernel

end Psi094.Billion.Chunks.C0394
