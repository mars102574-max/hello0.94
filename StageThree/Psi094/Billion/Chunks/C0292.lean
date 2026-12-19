import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0292

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (713031680, 715128832]. -/
theorem ok :
    checkFast (trim 715128832 ps) 2720 8
      783994263239086178365 783994973913765637369 22413583647540 22413588319878 p0292
      786294772714849031609 786295484637318383946 22416812756877 22416817433311 = true := by decide +kernel

end Psi094.Billion.Chunks.C0292
