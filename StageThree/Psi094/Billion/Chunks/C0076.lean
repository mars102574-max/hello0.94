import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0076

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (260046848, 262144000]. -/
theorem ok :
    checkFast (trim 262144000 ps) 992 8
      285926656962570579495 285927140948432668918 21304546234342 21304550021944 p0076
      288235807842587555245 288236294908739967291 21313377698617 21313381490315 = true := by decide +kernel

end Psi094.Billion.Chunks.C0076
