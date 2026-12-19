import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0312

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (754974720, 757071872]. -/
theorem ok :
    checkFast (trim 757071872 ps) 2880 8
      830091597559900138472 830092328029185473980 22476429942907 22476434697165 p0312
      832404563678883589275 832405295277493887058 22479479905249 22479484663603 = true := by decide +kernel

end Psi094.Billion.Chunks.C0312
