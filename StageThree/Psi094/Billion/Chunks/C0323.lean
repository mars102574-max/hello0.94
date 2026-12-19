import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0323

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (778043392, 780140544]. -/
theorem ok :
    checkFast (trim 780140544 ps) 2968 8
      855456167336486125207 855456909405473025204 22509523058259 22509527857573 p0323
      857759369310692839736 857760112368773882602 22512482712750 22512487516160 = true := by decide +kernel

end Psi094.Billion.Chunks.C0323
