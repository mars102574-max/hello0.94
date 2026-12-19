import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0089

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (287309824, 289406976]. -/
theorem ok :
    checkFast (trim 289406976 ps) 1096 8
      315898631868195650024 315899139319886049383 21414166813516 21414170654366 p0089
      318203940486357381761 318204449194123116634 21422163295153 21422167140099 = true := by decide +kernel

end Psi094.Billion.Chunks.C0089
