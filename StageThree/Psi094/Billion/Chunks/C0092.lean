import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0092

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (293601280, 295698432]. -/
theorem ok :
    checkFast (trim 295698432 ps) 1120 8
      322817120189382588636 322817631388567974349 21437983875114 21437987728252 p0092
      325122879366205347249 325123391801753871092 21445809611718 21445813468952 = true := by decide +kernel

end Psi094.Billion.Chunks.C0092
