import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0146

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (406847488, 408944640]. -/
theorem ok :
    checkFast (trim 408944640 ps) 1552 8
      447334570612303744349 447335142132514071296 21796661759661 21796665833983 p0146
      449640291396153234759 449640863935405453273 21802314786509 21802318864927 = true := by decide +kernel

end Psi094.Billion.Chunks.C0146
