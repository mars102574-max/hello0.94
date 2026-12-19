import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0279

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (685768704, 687865856]. -/
theorem ok :
    checkFast (trim 687865856 ps) 2616 8
      754008978430103873918 754009676418181173436 22370718719279 22370723338369 p0279
      756317966179693561657 756318665125133739484 22374076007667 22374080630853 = true := by decide +kernel

end Psi094.Billion.Chunks.C0279
