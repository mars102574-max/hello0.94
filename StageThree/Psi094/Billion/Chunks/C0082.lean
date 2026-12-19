import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0082

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (272629760, 274726912]. -/
theorem ok :
    checkFast (trim 274726912 ps) 1040 8
      299758813971203243860 299759312373234504431 21356501318340 21356505130518 p0082
      302066936312749644443 302067436015943285803 21364926734221 21364930550495 = true := by decide +kernel

end Psi094.Billion.Chunks.C0082
