import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0198

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (515899392, 517996544]. -/
theorem ok :
    checkFast (trim 517996544 ps) 1968 8
      567221645202217310678 567222267299217866573 22057766393063 22057770680377 p0198
      569534768182702849041 569535391223374383576 22062226890679 22062231182089 = true := by decide +kernel

end Psi094.Billion.Chunks.C0198
