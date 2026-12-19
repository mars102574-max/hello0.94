import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0207

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (534773760, 536870912]. -/
theorem ok :
    checkFast (trim 536870912 ps) 2040 8
      587980660390097087778 587981290937360885630 22097274035279 22097278359457 p0207
      590291177948816443155 590291809419730887056 22101577410587 22101581738861 = true := by decide +kernel

end Psi094.Billion.Chunks.C0207
