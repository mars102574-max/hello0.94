import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0368

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (872415232, 874512384]. -/
theorem ok :
    checkFast (trim 874512384 ps) 3328 8
      959232410940990316528 959233203370490055430 22635398568327 22635403551961 p0368
      961539013091811158292 961539806636689699044 22638038450915 22638043438645 = true := by decide +kernel

end Psi094.Billion.Chunks.C0368
