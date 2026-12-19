import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0276

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (679477248, 681574400]. -/
theorem ok :
    checkFast (trim 681574400 ps) 2592 8
      747094335809652445138 747095030863766533466 22360584904583 22360589511385 p0276
      749397449344191375884 749398145281493715214 22363973231220 22363977842118 = true := by decide +kernel

end Psi094.Billion.Chunks.C0276
