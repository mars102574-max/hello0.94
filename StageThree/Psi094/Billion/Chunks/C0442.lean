import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0442

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (1027604480, 1029701632]. -/
theorem ok :
    checkFast (trim 1029701632 ps) 3920 8
      1129866120763067805619 1129867009710817108509 22815410607699 22815415894437 p0442
      1132175061803759282640 1132175952893183505067 22817652220020 22817657510854 = true := by decide +kernel

end Psi094.Billion.Chunks.C0442
