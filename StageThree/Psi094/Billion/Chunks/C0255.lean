import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0255

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (635437056, 637534208]. -/
theorem ok :
    checkFast (trim 637534208 ps) 2424 8
      698670034547165444830 698670709749734294347 22286905895711 22286910416497 p0255
      700982277214694156533 700982953370522317381 22290528670208 22290533195090 = true := by decide +kernel

end Psi094.Billion.Chunks.C0255
