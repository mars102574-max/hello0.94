import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0185

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (488636416, 490733568]. -/
theorem ok :
    checkFast (trim 490733568 ps) 1864 8
      537266372338726053978 537266982214178017667 21998070544273 21998074778339 p0185
      539573820878752868572 539574431705637370142 22002779378786 22002783616948 = true := by decide +kernel

end Psi094.Billion.Chunks.C0185
