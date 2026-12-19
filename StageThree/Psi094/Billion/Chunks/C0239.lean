import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0239

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (601882624, 603979776]. -/
theorem ok :
    checkFast (trim 603979776 ps) 2296 8
      661782340416689811987 661783000795401530535 22227256774380 22227261229630 p0239
      664094051940825329868 664094713222499762182 22231081164309 22231085623655 = true := by decide +kernel

end Psi094.Billion.Chunks.C0239
