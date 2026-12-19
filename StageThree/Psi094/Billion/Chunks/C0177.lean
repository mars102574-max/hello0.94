import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0177

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (471859200, 473956352]. -/
theorem ok :
    checkFast (trim 473956352 ps) 1800 8
      518820900426412120636 518821502657435123372 21959655766907 21959659968205 p0177
      521121890735941391753 521122493925130944109 21964531655710 21964535861104 = true := by decide +kernel

end Psi094.Billion.Chunks.C0177
