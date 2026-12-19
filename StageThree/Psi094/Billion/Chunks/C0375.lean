import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0375

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (887095296, 889192448]. -/
theorem ok :
    checkFast (trim 889192448 ps) 3384 8
      975362754873893547162 975363555168880849832 22653746016585 22653751028891 p0375
      977669959263806763310 977670760911141134912 22656342265589 22656347281991 = true := by decide +kernel

end Psi094.Billion.Chunks.C0375
