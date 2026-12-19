import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0402

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (943718400, 945815552]. -/
theorem ok :
    checkFast (trim 945815552 ps) 3600 8
      1037617626167812291215 1037618460205711480277 22721778694172 22721783817070 p0402
      1039924498793027301999 1039925333754629333542 22724219340563 22724224467557 = true := by decide +kernel

end Psi094.Billion.Chunks.C0402
