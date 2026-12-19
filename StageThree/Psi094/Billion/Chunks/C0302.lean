import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0302

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (734003200, 736100352]. -/
theorem ok :
    checkFast (trim 736100352 ps) 2800 8
      807043880041545952697 807044600834740572214 22445455760040 22445460473338 p0302
      809349234378945287771 809349956173099534434 22448592740277 22448597457671 = true := by decide +kernel

end Psi094.Billion.Chunks.C0302
