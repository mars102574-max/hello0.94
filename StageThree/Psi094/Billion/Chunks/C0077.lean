import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0077

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (262144000, 264241152]. -/
theorem ok :
    checkFast (trim 264241152 ps) 1000 8
      288235807842587555245 288236294908739967291 21313377698617 21313381490315 p0077
      290537886314315133425 290538376496786296862 21322138791541 21322142587335 = true := by decide +kernel

end Psi094.Billion.Chunks.C0077
