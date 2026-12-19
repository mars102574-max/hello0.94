import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0393

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (924844032, 926941184]. -/
theorem ok :
    checkFast (trim 926941184 ps) 3528 8
      1016876920201230586412 1016877742699095479089 22699565599692 22699570685726 p0393
      1019183435867978269269 1019184259426794265125 22702055998967 22702061089097 = true := by decide +kernel

end Psi094.Billion.Chunks.C0393
