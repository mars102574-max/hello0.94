import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0176

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (469762048, 471859200]. -/
theorem ok :
    checkFast (trim 471859200 ps) 1792 8
      516513274919717755955 516513876197636873360 21954758159046 21954762356248 p0176
      518820900426412120636 518821502657435123372 21959655766907 21959659968205 = true := by decide +kernel

end Psi094.Billion.Chunks.C0176
