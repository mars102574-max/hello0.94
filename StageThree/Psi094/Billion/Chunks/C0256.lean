import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0256

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (637534208, 639631360]. -/
theorem ok :
    checkFast (trim 639631360 ps) 2432 8
      700982277214694156533 700982953370522317381 22290528670208 22290533195090 p0256
      703284161336651530552 703284838371325018168 22294139547189 22294144076167 = true := by decide +kernel

end Psi094.Billion.Chunks.C0256
