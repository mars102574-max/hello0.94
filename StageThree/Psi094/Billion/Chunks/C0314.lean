import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0314

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (759169024, 761266176]. -/
theorem ok :
    checkFast (trim 761266176 ps) 2896 8
      834704606024916532665 834705338709595594279 22482521430567 22482526193017 p0314
      837010074146997593482 837010807743897914616 22485554566405 22485559332951 = true := by decide +kernel

end Psi094.Billion.Chunks.C0314
