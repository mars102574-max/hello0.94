import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0433

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (1008730112, 1010827264]. -/
theorem ok :
    checkFast (trim 1010827264 ps) 3848 8
      1109111329701553755246 1109112206712097067830 22795027749094 22795032998968 p0433
      1111417082112841141751 1111417960522757973816 22797311260865 22797316514835 = true := by decide +kernel

end Psi094.Billion.Chunks.C0433
