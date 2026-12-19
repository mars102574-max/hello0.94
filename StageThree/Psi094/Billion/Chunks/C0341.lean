import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0341

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (815792128, 817889280]. -/
theorem ok :
    checkFast (trim 817889280 ps) 3112 8
      896978079805294862408 896978840894122062073 22561614895163 22561619768205 p0341
      899287123232746187297 899287885524868680635 22564437774279 22564442651417 = true := by decide +kernel

end Psi094.Billion.Chunks.C0341
