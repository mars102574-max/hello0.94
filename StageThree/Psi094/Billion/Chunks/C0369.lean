import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0369

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (874512384, 876609536]. -/
theorem ok :
    checkFast (trim 876609536 ps) 3336 8
      961539013091811158292 961539806636689699044 22638038450915 22638043438645 p0369
      963841027601781228575 963841822378917167375 22640672010404 22640677002230 = true := by decide +kernel

end Psi094.Billion.Chunks.C0369
