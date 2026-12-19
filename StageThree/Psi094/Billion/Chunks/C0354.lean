import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0354

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (843055104, 845152256]. -/
theorem ok :
    checkFast (trim 845152256 ps) 3216 8
      926957315253119249493 926958091407444913227 22597758831953 22597763758243 p0354
      929263266302911501662 929264043614755089047 22600490536948 22600495467334 = true := by decide +kernel

end Psi094.Billion.Chunks.C0354
