import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0278

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (683671552, 685768704]. -/
theorem ok :
    checkFast (trim 685768704 ps) 2608 8
      751698574139478940283 751699271062019497983 22367351148197 22367355763191 p0278
      754008978430103873918 754009676418181173436 22370718719279 22370723338369 = true := by decide +kernel

end Psi094.Billion.Chunks.C0278
