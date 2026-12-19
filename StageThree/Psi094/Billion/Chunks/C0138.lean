import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0138

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (390070272, 392167424]. -/
theorem ok :
    checkFast (trim 392167424 ps) 1488 8
      428889921359476143960 428890484604640259763 21750359708462 21750363750016 p0138
      431196174928111306166 431196739215834694016 21756255224843 21756259270493 = true := by decide +kernel

end Psi094.Billion.Chunks.C0138
