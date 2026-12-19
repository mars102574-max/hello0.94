import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0262

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (650117120, 652214272]. -/
theorem ok :
    checkFast (trim 652214272 ps) 2480 8
      714814180780732211943 714814862579243283643 22312018168956 22312022718414 p0262
      717119484943497344493 717120167622882760992 22315559270152 22315563823706 = true := by decide +kernel

end Psi094.Billion.Chunks.C0262
