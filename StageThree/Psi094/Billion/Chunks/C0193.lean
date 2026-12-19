import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0193

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (505413632, 507510784]. -/
theorem ok :
    checkFast (trim 507510784 ps) 1928 8
      555703230458972146154 555703847859562482640 22035188367764 22035192634598 p0193
      558008631704440323134 558009250059104143259 22039741215526 22039745486456 = true := by decide +kernel

end Psi094.Billion.Chunks.C0193
