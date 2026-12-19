import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0080

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (268435456, 270532608]. -/
theorem ok :
    checkFast (trim 270532608 ps) 1024 8
      295149197820190826996 295149693601379470212 21339454289034 21339458093020 p0080
      297453851109171395454 297454348203559716696 21348010841165 21348014649247 = true := by decide +kernel

end Psi094.Billion.Chunks.C0080
