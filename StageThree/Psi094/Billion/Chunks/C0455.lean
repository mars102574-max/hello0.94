import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0455

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (1054867456, 1056964608]. -/
theorem ok :
    checkFast (trim 1056964608 ps) 4024 8
      1159841971782292099971 1159842882190196096489 22844201045095 22844206385081 p0455
      1162143623118645861819 1162144535564773005087 22846384780414 22846390124496 = true := by decide +kernel

end Psi094.Billion.Chunks.C0455
