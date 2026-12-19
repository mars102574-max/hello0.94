import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0221

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (564133888, 566231040]. -/
theorem ok :
    checkFast (trim 566231040 ps) 2152 8
      620269381054425523994 620270024581681407972 22156040523100 22156044904622 p0221
      622573241640619685112 622573886133984618518 22160120345951 22160124731569 = true := by decide +kernel

end Psi094.Billion.Chunks.C0221
