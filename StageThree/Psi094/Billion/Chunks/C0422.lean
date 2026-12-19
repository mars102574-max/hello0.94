import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0422

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (985661440, 987758592]. -/
theorem ok :
    checkFast (trim 987758592 ps) 3760 8
      1083746373227700890149 1083747235340712502675 22769591038999 22769596243817 p0422
      1086051514064933455539 1086052377129860483729 22771927938071 22771933146985 = true := by decide +kernel

end Psi094.Billion.Chunks.C0422
