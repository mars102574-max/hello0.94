import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0254

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (633339904, 635437056]. -/
theorem ok :
    checkFast (trim 635437056 ps) 2416 8
      696365704439632778287 696366378658688721190 22283271145028 22283275661718 p0254
      698670034547165444830 698670709749734294347 22286905895711 22286910416497 = true := by decide +kernel

end Psi094.Billion.Chunks.C0254
