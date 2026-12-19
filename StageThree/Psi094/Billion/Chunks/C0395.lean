import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0395

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (929038336, 931135488]. -/
theorem ok :
    checkFast (trim 931135488 ps) 3544 8
      1021482360160316302011 1021483184929936883828 22704540770196 22704545864422 p0395
      1023785634260398669357 1023786460397987035883 22707019938773 22707025037095 = true := by decide +kernel

end Psi094.Billion.Chunks.C0395
