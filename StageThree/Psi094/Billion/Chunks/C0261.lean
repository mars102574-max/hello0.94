import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0261

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (648019968, 650117120]. -/
theorem ok :
    checkFast (trim 650117120 ps) 2472 8
      712507257133855007705 712507937999674239191 22308465626334 22308470171696 p0261
      714814180780732211943 714814862579243283643 22312018168956 22312022718414 = true := by decide +kernel

end Psi094.Billion.Chunks.C0261
