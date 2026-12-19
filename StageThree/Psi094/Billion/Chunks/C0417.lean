import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0417

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (975175680, 977272832]. -/
theorem ok :
    checkFast (trim 977272832 ps) 3720 8
      1072216069920428331447 1072216924454900849659 22757831454994 22757836639332 p0417
      1074520192122513572670 1074521048532218874503 22760193455119 22760198643553 = true := by decide +kernel

end Psi094.Billion.Chunks.C0417
