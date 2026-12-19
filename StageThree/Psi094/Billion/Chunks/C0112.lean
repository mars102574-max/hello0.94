import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0112

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (335544320, 337641472]. -/
theorem ok :
    checkFast (trim 337641472 ps) 1280 8
      368933422453859362350 368933957384214608480 21584803153184 21584807088242 p0112
      371237070356818742280 371237606421434256639 21591653712889 21591657652043 = true := by decide +kernel

end Psi094.Billion.Chunks.C0112
