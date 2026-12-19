import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0197

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (513802240, 515899392]. -/
theorem ok :
    checkFast (trim 515899392 ps) 1960 8
      564920746371224211587 564921367528712437162 22053287726273 22053292009491 p0197
      567221645202217310678 567222267299217866573 22057766393063 22057770680377 = true := by decide +kernel

end Psi094.Billion.Chunks.C0197
