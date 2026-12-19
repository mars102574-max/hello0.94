import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0380

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (897581056, 899678208]. -/
theorem ok :
    checkFast (trim 899678208 ps) 3424 8
      986886324482648156096 986887130852673779200 22666666387687 22666671420473 p0380
      989191065317482694324 989191872715345712086 22669232341959 22669237378841 = true := by decide +kernel

end Psi094.Billion.Chunks.C0380
