import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0075

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (257949696, 260046848]. -/
theorem ok :
    checkFast (trim 260046848 ps) 984 8
      283621476527745930658 283621956797432210734 21295643259719 21295647043225 p0075
      285926656962570579495 285927140948432668918 21304546234342 21304550021944 = true := by decide +kernel

end Psi094.Billion.Chunks.C0075
