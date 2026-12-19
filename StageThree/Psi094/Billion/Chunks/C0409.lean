import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0409

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (958398464, 960495616]. -/
theorem ok :
    checkFast (trim 960495616 ps) 3656 8
      1053763759501973017856 1053764602907310019383 22738750530725 22738755682295 p0409
      1056078038296435160026 1056078882984098914052 22741153833738 22741158989404 = true := by decide +kernel

end Psi094.Billion.Chunks.C0409
