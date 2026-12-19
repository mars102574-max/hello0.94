import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0416

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (973078528, 975175680]. -/
theorem ok :
    checkFast (trim 975175680 ps) 3712 8
      1069910267947054686576 1069911121141928934829 22755464369809 22755469550051 p0416
      1072216069920428331447 1072216924454900849659 22757831454994 22757836639332 = true := by decide +kernel

end Psi094.Billion.Chunks.C0416
