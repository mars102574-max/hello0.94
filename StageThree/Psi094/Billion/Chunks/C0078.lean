import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0078

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (264241152, 266338304]. -/
theorem ok :
    checkFast (trim 266338304 ps) 1008 8
      290537886314315133425 290538376496786296862 21322138791541 21322142587335 p0078
      292848233936658144461 292848726501195809371 21330830626512 21330834426402 = true := by decide +kernel

end Psi094.Billion.Chunks.C0078
