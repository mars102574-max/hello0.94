import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0396

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (931135488, 933232640]. -/
theorem ok :
    checkFast (trim 933232640 ps) 3552 8
      1023785634260398669357 1023786460397987035883 22707019938773 22707025037095 p0396
      1026094083417172750998 1026094910963861297466 22709493529886 22709498632304 = true := by decide +kernel

end Psi094.Billion.Chunks.C0396
