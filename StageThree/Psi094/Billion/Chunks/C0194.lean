import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0194

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (507510784, 509607936]. -/
theorem ok :
    checkFast (trim 509607936 ps) 1936 8
      558008631704440323134 558009250059104143259 22039741215526 22039745486456 p0194
      560317697497557513800 560318316802352489392 22044275288899 22044279563925 = true := by decide +kernel

end Psi094.Billion.Chunks.C0194
