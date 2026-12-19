import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0355

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (845152256, 847249408]. -/
theorem ok :
    checkFast (trim 847249408 ps) 3224 8
      929263266302911501662 929264043614755089047 22600490536948 22600495467334 p0355
      931564631985517727728 931565410269328069803 22603215471884 22603220406366 = true := by decide +kernel

end Psi094.Billion.Chunks.C0355
