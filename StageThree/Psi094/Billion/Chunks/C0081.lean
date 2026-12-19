import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0081

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (270532608, 272629760]. -/
theorem ok :
    checkFast (trim 272629760 ps) 1032 8
      297453851109171395454 297454348203559716696 21348010841165 21348014649247 p0081
      299758813971203243860 299759312373234504431 21356501318340 21356505130518 = true := by decide +kernel

end Psi094.Billion.Chunks.C0081
