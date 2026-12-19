import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0457

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (1059061760, 1061158912]. -/
theorem ok :
    checkFast (trim 1061158912 ps) 4040 8
      1164450551280519249774 1164451465524090608052 22848564187205 22848569535383 p0457
      1166754069865449045201 1166754985908921194048 22850739282592 22850744634866 = true := by decide +kernel

end Psi094.Billion.Chunks.C0457
