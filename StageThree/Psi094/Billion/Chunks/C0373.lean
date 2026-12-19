import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0373

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (882900992, 884998144]. -/
theorem ok :
    checkFast (trim 884998144 ps) 3368 8
      970756939839511765688 970757737869965901924 22648535054423 22648540058537 p0373
      973059103239547025807 973059902400489587427 22651143622578 22651148630788 = true := by decide +kernel

end Psi094.Billion.Chunks.C0373
