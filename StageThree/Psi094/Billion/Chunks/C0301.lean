import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0301

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (731906048, 734003200]. -/
theorem ok :
    checkFast (trim 734003200 ps) 2792 8
      804738960721650986670 804739680416928473875 22442309804141 22442314513343 p0301
      807043880041545952697 807044600834740572214 22445455760040 22445460473338 = true := by decide +kernel

end Psi094.Billion.Chunks.C0301
