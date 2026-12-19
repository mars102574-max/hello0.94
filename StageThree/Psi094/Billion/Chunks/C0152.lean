import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0152

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (419430400, 421527552]. -/
theorem ok :
    checkFast (trim 421527552 ps) 1600 8
      461167310605045612002 461167888264269212848 21830152000239 21830156099137 p0152
      463471510765387056467 463472089426988453513 21835635857800 21835639960794 = true := by decide +kernel

end Psi094.Billion.Chunks.C0152
