import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0324

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (780140544, 782237696]. -/
theorem ok :
    checkFast (trim 782237696 ps) 2976 8
      857759369310692839736 857760112368773882602 22512482712750 22512487516160 p0324
      860066937165367477255 860067681421276000896 22515434421830 22515439229336 = true := by decide +kernel

end Psi094.Billion.Chunks.C0324
