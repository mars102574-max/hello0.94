import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0356

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (847249408, 849346560]. -/
theorem ok :
    checkFast (trim 849346560 ps) 3232 8
      931564631985517727728 931565410269328069803 22603215471884 22603220406366 p0356
      933872521191774448691 933873300796554128804 22605933670238 22605938608816 = true := by decide +kernel

end Psi094.Billion.Chunks.C0356
