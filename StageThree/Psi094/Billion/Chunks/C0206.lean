import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0206

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (532676608, 534773760]. -/
theorem ok :
    checkFast (trim 534773760 ps) 2032 8
      585674939694066857485 585675569287103288957 22092953750741 22092958070823 p0206
      587980660390097087778 587981290937360885630 22097274035279 22097278359457 = true := by decide +kernel

end Psi094.Billion.Chunks.C0206
