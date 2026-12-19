import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0079

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (266338304, 268435456]. -/
theorem ok :
    checkFast (trim 268435456 ps) 1016 8
      292848233936658144461 292848726501195809371 21330830626512 21330834426402 p0079
      295149197820190826996 295149693601379470212 21339454289034 21339458093020 = true := by decide +kernel

end Psi094.Billion.Chunks.C0079
