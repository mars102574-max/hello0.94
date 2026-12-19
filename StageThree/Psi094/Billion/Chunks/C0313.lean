import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0313

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (757071872, 759169024]. -/
theorem ok :
    checkFast (trim 759169024 ps) 2888 8
      832404563678883589275 832405295277493887058 22479479905249 22479484663603 p0313
      834704606024916532665 834705338709595594279 22482521430567 22482526193017 = true := by decide +kernel

end Psi094.Billion.Chunks.C0313
