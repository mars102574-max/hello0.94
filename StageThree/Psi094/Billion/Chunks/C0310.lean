import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0310

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (750780416, 752877568]. -/
theorem ok :
    checkFast (trim 752877568 ps) 2864 8
      825483916617563087549 825484645102043218542 22470304519074 22470309265140 p0310
      827790706987052843514 827791436549529630750 22473371496629 22473376246791 = true := by decide +kernel

end Psi094.Billion.Chunks.C0310
