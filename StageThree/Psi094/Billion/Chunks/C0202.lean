import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0202

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (524288000, 526385152]. -/
theorem ok :
    checkFast (trim 526385152 ps) 2000 8
      576450033647171017612 576450659467364593642 22075500827968 22075505131666 p0202
      578754403995509437104 578755030747338895510 22079890099573 22079894407367 = true := by decide +kernel

end Psi094.Billion.Chunks.C0202
