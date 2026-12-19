import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0163

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (442499072, 444596224]. -/
theorem ok :
    checkFast (trim 444596224 ps) 1688 8
      486534019980441966251 486534608608562933108 21889020673858 21889024817812 p0163
      488842611300438324528 488843200906624474853 21894219318269 21894223466319 = true := by decide +kernel

end Psi094.Billion.Chunks.C0163
