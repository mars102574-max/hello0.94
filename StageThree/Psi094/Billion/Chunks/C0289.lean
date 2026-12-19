import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0289

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (706740224, 708837376]. -/
theorem ok :
    checkFast (trim 708837376 ps) 2696 8
      777074955883554662765 777075663585506632199 22403839025752 22403843685802 p0289
      779382338088370968705 779383046680975574022 22407096838422 22407101502568 = true := by decide +kernel

end Psi094.Billion.Chunks.C0289
