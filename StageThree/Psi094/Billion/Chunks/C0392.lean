import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0392

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (922746880, 924844032]. -/
theorem ok :
    checkFast (trim 924844032 ps) 3520 8
      1014571077839068920005 1014571899131922038626 22697069546821 22697074628759 p0392
      1016876920201230586412 1016877742699095479089 22699565599692 22699570685726 = true := by decide +kernel

end Psi094.Billion.Chunks.C0392
