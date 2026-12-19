import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0408

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (956301312, 958398464]. -/
theorem ok :
    checkFast (trim 958398464 ps) 3648 8
      1051454898547424220859 1051455740506126504471 22736341963064 22736347110538 p0408
      1053763759501973017856 1053764602907310019383 22738750530725 22738755682295 = true := by decide +kernel

end Psi094.Billion.Chunks.C0408
