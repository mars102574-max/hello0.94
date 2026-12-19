import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0343

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (819986432, 822083584]. -/
theorem ok :
    checkFast (trim 822083584 ps) 3128 8
      901589832189980857185 901590595773286333857 22567253424483 22567258305717 p0343
      903893685431332164875 903894450312380751070 22570061882701 22570066768031 = true := by decide +kernel

end Psi094.Billion.Chunks.C0343
