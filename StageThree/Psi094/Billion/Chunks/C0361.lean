import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0361

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (857735168, 859832320]. -/
theorem ok :
    checkFast (trim 859832320 ps) 3272 8
      943094455131977507448 943095239378134127794 22616739758741 22616744713703 p0361
      945396873658714745565 945397658995228078794 22619424767738 22619429726796 = true := by decide +kernel

end Psi094.Billion.Chunks.C0361
