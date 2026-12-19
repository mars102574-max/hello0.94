import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0456

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (1056964608, 1059061760]. -/
theorem ok :
    checkFast (trim 1059061760 ps) 4032 8
      1162143623118645861819 1162144535564773005087 22846384780414 22846390124496 p0456
      1164450551280519249774 1164451465524090608052 22848564187205 22848569535383 = true := by decide +kernel

end Psi094.Billion.Chunks.C0456
