import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0184

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (486539264, 488636416]. -/
theorem ok :
    checkFast (trim 488636416 ps) 1856 8
      534963568699001543973 534964177600987863959 21993341456558 21993345686528 p0184
      537266372338726053978 537266982214178017667 21998070544273 21998074778339 = true := by decide +kernel

end Psi094.Billion.Chunks.C0184
