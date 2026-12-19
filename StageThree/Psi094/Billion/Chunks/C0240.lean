import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0240

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (603979776, 606076928]. -/
theorem ok :
    checkFast (trim 606076928 ps) 2304 8
      664094051940825329868 664094713222499762182 22231081164309 22231085623655 p0240
      666395899345290380641 666396561508987548149 22234892298027 22234896761469 = true := by decide +kernel

end Psi094.Billion.Chunks.C0240
