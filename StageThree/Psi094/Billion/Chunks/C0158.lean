import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0158

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (432013312, 434110464]. -/
theorem ok :
    checkFast (trim 434110464 ps) 1648 8
      475003771161800081291 475004354824567918306 21862652235308 21862656358782 p0158
      477305835366711065821 477306420030030151978 21867976754970 21867980882540 = true := by decide +kernel

end Psi094.Billion.Chunks.C0158
