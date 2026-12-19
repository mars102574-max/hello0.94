import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0311

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (752877568, 754974720]. -/
theorem ok :
    checkFast (trim 754974720 ps) 2872 8
      827790706987052843514 827791436549529630750 22473371496629 22473376246791 p0311
      830091597559900138472 830092328029185473980 22476429942907 22476434697165 = true := by decide +kernel

end Psi094.Billion.Chunks.C0311
