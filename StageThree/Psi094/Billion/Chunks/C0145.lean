import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0145

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (404750336, 406847488]. -/
theorem ok :
    checkFast (trim 406847488 ps) 1544 8
      445028174519353622593 445028745016818999372 21790979518440 21790983588666 p0145
      447334570612303744349 447335142132514071296 21796661759661 21796665833983 = true := by decide +kernel

end Psi094.Billion.Chunks.C0145
