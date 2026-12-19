import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0071

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (249561088, 251658240]. -/
theorem ok :
    checkFast (trim 251658240 ps) 952 8
      274398319640879966542 274398789419629810775 21259292465280 21259296232402 p0071
      276706107933063181213 276706580131286339203 21268493451224 21268497222442 = true := by decide +kernel

end Psi094.Billion.Chunks.C0071
