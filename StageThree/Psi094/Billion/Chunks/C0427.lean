import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0427

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (996147200, 998244352]. -/
theorem ok :
    checkFast (trim 998244352 ps) 3800 8
      1095276139270429420031 1095277007786090428623 22781226180240 22781231405538 p0427
      1097583868985668411185 1097584738868883883425 22783538506150 22783543735544 = true := by decide +kernel

end Psi094.Billion.Chunks.C0427
