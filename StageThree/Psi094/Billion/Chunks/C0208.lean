import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0208

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (536870912, 538968064]. -/
theorem ok :
    checkFast (trim 538968064 ps) 2048 8
      590291177948816443155 590291809419730887056 22101577410587 22101581738861 p0208
      592595247528355769963 592595879936257747250 22105864009514 22105868341884 = true := by decide +kernel

end Psi094.Billion.Chunks.C0208
