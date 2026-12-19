import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0111

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (333447168, 335544320]. -/
theorem ok :
    checkFast (trim 335544320 ps) 1272 8
      366624853812071563597 366625387601271665423 21577909642720 21577913573682 p0111
      368933422453859362350 368933957384214608480 21584803153184 21584807088242 = true := by decide +kernel

end Psi094.Billion.Chunks.C0111
