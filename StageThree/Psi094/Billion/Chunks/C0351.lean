import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0351

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (836763648, 838860800]. -/
theorem ok :
    checkFast (trim 838860800 ps) 3192 8
      920036780259870636143 920037553026596901921 22589522758127 22589527672129 p0351
      922343356096868582215 922344130019493659627 22592274976643 22592279894741 = true := by decide +kernel

end Psi094.Billion.Chunks.C0351
