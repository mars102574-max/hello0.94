import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0463

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (1071644672, 1073741824]. -/
theorem ok :
    checkFast (trim 1073741824 ps) 4088 8
      1178296284865010754669 1178297208959080284010 22861550680818 22861556053572 p0463
      1180600100642160971713 1180601025771048394560 22863700261868 22863705638718 = true := by decide +kernel

end Psi094.Billion.Chunks.C0463
