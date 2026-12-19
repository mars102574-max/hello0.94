import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0087

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (283115520, 285212672]. -/
theorem ok :
    checkFast (trim 285212672 ps) 1080 8
      311291239674791895683 311291744599525327581 21397997237715 21398001070373 p0087
      313590932634458116201 313591438822694103034 21406111749507 21406115586261 = true := by decide +kernel

end Psi094.Billion.Chunks.C0087
