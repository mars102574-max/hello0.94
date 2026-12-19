import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0097

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (304087040, 306184192]. -/
theorem ok :
    checkFast (trim 306184192 ps) 1160 8
      334342726792746413606 334343244114840486840 21476567178904 21476571052522 p0097
      336653750372222469259 336654268907940592998 21484123987829 21484127865543 = true := by decide +kernel

end Psi094.Billion.Chunks.C0097
