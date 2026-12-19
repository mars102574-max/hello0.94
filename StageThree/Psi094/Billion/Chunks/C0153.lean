import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0153

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (421527552, 423624704]. -/
theorem ok :
    checkFast (trim 423624704 ps) 1608 8
      463471510765387056467 463472089426988453513 21835635857800 21835639960794 p0153
      465780128079979353218 465780707757620675149 21841092500761 21841096607851 = true := by decide +kernel

end Psi094.Billion.Chunks.C0153
