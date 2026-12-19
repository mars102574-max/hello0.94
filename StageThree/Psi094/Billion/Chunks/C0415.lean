import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0415

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (970981376, 973078528]. -/
theorem ok :
    checkFast (trim 973078528 ps) 3704 8
      1067608912049785952614 1067609763571392739910 22753092177628 22753097353774 p0415
      1069910267947054686576 1069911121141928934829 22755464369809 22755469550051 = true := by decide +kernel

end Psi094.Billion.Chunks.C0415
