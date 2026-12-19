import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0295

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (719323136, 721420288]. -/
theorem ok :
    checkFast (trim 721420288 ps) 2744 8
      790906404834608841150 790907118588961657462 22423242663707 22423247348333 p0295
      793211813110002139730 793212527849587020376 22426443571074 22426448259796 = true := by decide +kernel

end Psi094.Billion.Chunks.C0295
