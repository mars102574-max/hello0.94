import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0414

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (968884224, 970981376]. -/
theorem ok :
    checkFast (trim 970981376 ps) 3696 8
      1065298286075350347832 1065299135929041633435 22750714856361 22750720028411 p0414
      1067608912049785952614 1067609763571392739910 22753092177628 22753097353774 = true := by decide +kernel

end Psi094.Billion.Chunks.C0414
