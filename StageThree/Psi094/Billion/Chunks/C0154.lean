import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0154

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (423624704, 425721856]. -/
theorem ok :
    checkFast (trim 425721856 ps) 1616 8
      465780128079979353218 465780707757620675149 21841092500761 21841096607851 p0154
      468091093969115497742 468091674647290015681 21846522197096 21846526308282 = true := by decide +kernel

end Psi094.Billion.Chunks.C0154
