import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0137

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (387973120, 390070272]. -/
theorem ok :
    checkFast (trim 390070272 ps) 1480 8
      426586600488829486072 426587162690763955743 21744432410031 21744436447489 p0137
      428889921359476143960 428890484604640259763 21750359708462 21750363750016 = true := by decide +kernel

end Psi094.Billion.Chunks.C0137
