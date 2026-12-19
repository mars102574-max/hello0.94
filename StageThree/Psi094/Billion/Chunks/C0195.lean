import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0195

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (509607936, 511705088]. -/
theorem ok :
    checkFast (trim 511705088 ps) 1944 8
      560317697497557513800 560318316802352489392 22044275288899 22044279563925 p0195
      562613138595175475245 562613758815910637170 22048790741708 22048795020830 = true := by decide +kernel

end Psi094.Billion.Chunks.C0195
