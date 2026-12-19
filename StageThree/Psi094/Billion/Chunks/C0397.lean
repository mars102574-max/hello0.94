import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0397

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (933232640, 935329792]. -/
theorem ok :
    checkFast (trim 935329792 ps) 3560 8
      1026094083417172750998 1026094910963861297466 22709493529886 22709498632304 p0397
      1028402424193517101736 1028403253120469497586 22711961568589 22711966675103 = true := by decide +kernel

end Psi094.Billion.Chunks.C0397
