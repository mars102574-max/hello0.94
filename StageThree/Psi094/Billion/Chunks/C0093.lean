import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0093

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (295698432, 297795584]. -/
theorem ok :
    checkFast (trim 297795584 ps) 1128 8
      325122879366205347249 325123391801753871092 21445809611718 21445813468952 p0093
      327429096880633802051 327429610546980538084 21453580041883 21453583903213 = true := by decide +kernel

end Psi094.Billion.Chunks.C0093
