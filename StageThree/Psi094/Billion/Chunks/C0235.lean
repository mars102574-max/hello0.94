import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0235

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (593494016, 595591168]. -/
theorem ok :
    checkFast (trim 595591168 ps) 2264 8
      652550957503555987380 652551614059239850243 22211824787250 22211829226116 p0235
      654861947652988124088 654862605246807955851 22215703137160 22215707580122 = true := by decide +kernel

end Psi094.Billion.Chunks.C0235
