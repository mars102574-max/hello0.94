import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0074

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (255852544, 257949696]. -/
theorem ok :
    checkFast (trim 257949696 ps) 976 8
      281317837096112797145 281318315089419182859 21286667606753 21286671386163 p0074
      283621476527745930658 283621956797432210734 21295643259719 21295647043225 = true := by decide +kernel

end Psi094.Billion.Chunks.C0074
