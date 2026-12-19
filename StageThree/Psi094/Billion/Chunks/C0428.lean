import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0428

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (998244352, 1000341504]. -/
theorem ok :
    checkFast (trim 1000341504 ps) 3808 8
      1097583868985668411185 1097584738868883883425 22783538506150 22783543735544 p0428
      1099887252611821724629 1099888123867035749595 22785845979314 22785851212804 = true := by decide +kernel

end Psi094.Billion.Chunks.C0428
