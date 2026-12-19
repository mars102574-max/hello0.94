import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0083

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (274726912, 276824064]. -/
theorem ok :
    checkFast (trim 276824064 ps) 1048 8
      302066936312749644443 302067436015943285803 21364926734221 21364930550495 p0083
      304373464907871141377 304373965904522333778 21373288077428 21373291897798 = true := by decide +kernel

end Psi094.Billion.Chunks.C0083
