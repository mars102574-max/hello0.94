import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0441

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (1025507328, 1027604480]. -/
theorem ok :
    checkFast (trim 1027604480 ps) 3912 8
      1127565618000462323727 1127566505256377973811 22813164415969 22813169698611 p0441
      1129866120763067805619 1129867009710817108509 22815410607699 22815415894437 = true := by decide +kernel

end Psi094.Billion.Chunks.C0441
