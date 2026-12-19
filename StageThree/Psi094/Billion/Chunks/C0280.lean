import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0280

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (687865856, 689963008]. -/
theorem ok :
    checkFast (trim 689963008 ps) 2624 8
      756317966179693561657 756318665125133739484 22374076007667 22374080630853 p0280
      758626211039269228435 758626911092050563390 22377423075932 22377427703214 = true := by decide +kernel

end Psi094.Billion.Chunks.C0280
