import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0374

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (884998144, 887095296]. -/
theorem ok :
    checkFast (trim 887095296 ps) 3376 8
      973059103239547025807 973059902400489587427 22651143622578 22651148630788 p0374
      975362754873893547162 975363555168880849832 22653746016585 22653751028891 = true := by decide +kernel

end Psi094.Billion.Chunks.C0374
