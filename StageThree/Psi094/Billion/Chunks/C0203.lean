import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0203

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (526385152, 528482304]. -/
theorem ok :
    checkFast (trim 528482304 ps) 2008 8
      578754403995509437104 578755030747338895510 22079890099573 22079894407367 p0203
      581065083391655724510 581065711062678621282 22084261918685 22084266230575 = true := by decide +kernel

end Psi094.Billion.Chunks.C0203
