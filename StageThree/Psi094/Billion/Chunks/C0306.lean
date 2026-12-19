import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0306

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (742391808, 744488960]. -/
theorem ok :
    checkFast (trim 744488960 ps) 2832 8
      816274600656191952895 816275325212225495612 22457950335517 22457955065199 p0306
      818575598906177807077 818576324578780954292 22461051919484 22461056653262 = true := by decide +kernel

end Psi094.Billion.Chunks.C0306
