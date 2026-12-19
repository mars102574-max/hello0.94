import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0458

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (1061158912, 1063256064]. -/
theorem ok :
    checkFast (trim 1063256064 ps) 4048 8
      1166754069865449045201 1166754985908921194048 22850739282592 22850744634866 p0458
      1169055648039560080873 1169056565625122699972 22852910083602 22852915439972 = true := by decide +kernel

end Psi094.Billion.Chunks.C0458
