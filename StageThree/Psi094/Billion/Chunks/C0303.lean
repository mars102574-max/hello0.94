import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0303

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (736100352, 738197504]. -/
theorem ok :
    checkFast (trim 738197504 ps) 2808 8
      809349234378945287771 809349956173099534434 22448592740277 22448597457671 p0303
      811653507277740682173 811654229920944317625 22451720795911 22451725517401 = true := by decide +kernel

end Psi094.Billion.Chunks.C0303
