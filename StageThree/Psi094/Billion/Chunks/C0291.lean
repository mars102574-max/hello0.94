import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0291

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (710934528, 713031680]. -/
theorem ok :
    checkFast (trim 713031680 ps) 2712 8
      781685170013957223472 781685879580670965231 22410345026786 22410349695028 p0291
      783994263239086178365 783994973913765637369 22413583647540 22413588319878 = true := by decide +kernel

end Psi094.Billion.Chunks.C0291
