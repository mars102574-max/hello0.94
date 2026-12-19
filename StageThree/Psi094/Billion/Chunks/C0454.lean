import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0454

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (1052770304, 1054867456]. -/
theorem ok :
    checkFast (trim 1054867456 ps) 4016 8
      1157538164636517058645 1157539074035343308344 22842012964016 22842018299906 p0454
      1159841971782292099971 1159842882190196096489 22844201045095 22844206385081 = true := by decide +kernel

end Psi094.Billion.Chunks.C0454
