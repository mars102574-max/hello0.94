import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0175

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (467664896, 469762048]. -/
theorem ok :
    checkFast (trim 469762048 ps) 1784 8
      514209776636293549659 514210376958106130156 21949838637798 21949842830904 p0175
      516513274919717755955 516513876197636873360 21954758159046 21954762356248 = true := by decide +kernel

end Psi094.Billion.Chunks.C0175
