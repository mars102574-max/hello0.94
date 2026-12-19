import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0218

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (557842432, 559939584]. -/
theorem ok :
    checkFast (trim 559939584 ps) 2128 8
      613350598937356361985 613351239692788829064 22143709429002 22143713798236 p0218
      615656294607210480026 615656936289946326188 22147835178873 22147839552203 = true := by decide +kernel

end Psi094.Billion.Chunks.C0218
