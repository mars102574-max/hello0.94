import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0423

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (987758592, 989855744]. -/
theorem ok :
    checkFast (trim 989855744 ps) 3768 8
      1086051514064933455539 1086052377129860483729 22771927938071 22771933146985 p0423
      1088356925422607092459 1088357789245599794219 22774259880820 22774265093830 = true := by decide +kernel

end Psi094.Billion.Chunks.C0423
