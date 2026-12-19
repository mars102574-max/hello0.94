import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0443

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (1029701632, 1031798784]. -/
theorem ok :
    checkFast (trim 1031798784 ps) 3928 8
      1132175061803759282640 1132175952893183505067 22817652220020 22817657510854 p0443
      1134480715506339733671 1134481608283585043526 22819889271588 22819894566518 = true := by decide +kernel

end Psi094.Billion.Chunks.C0443
