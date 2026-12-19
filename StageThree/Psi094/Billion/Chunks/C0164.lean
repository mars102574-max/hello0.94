import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0164

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (444596224, 446693376]. -/
theorem ok :
    checkFast (trim 446693376 ps) 1696 8
      488842611300438324528 488843200906624474853 21894219318269 21894223466319 p0164
      491147009512335502246 491147600094594683260 21899393498249 21899397650395 = true := by decide +kernel

end Psi094.Billion.Chunks.C0164
