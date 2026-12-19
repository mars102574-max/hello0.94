import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0178

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (473956352, 476053504]. -/
theorem ok :
    checkFast (trim 476053504 ps) 1808 8
      521121890735941391753 521122493925130944109 21964531655710 21964535861104 p0178
      523425774505035386385 523426378649028289318 21969386017243 21969390226733 = true := by decide +kernel

end Psi094.Billion.Chunks.C0178
