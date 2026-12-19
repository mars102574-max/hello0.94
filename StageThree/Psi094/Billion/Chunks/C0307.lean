import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0307

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (744488960, 746586112]. -/
theorem ok :
    checkFast (trim 746586112 ps) 2840 8
      818575598906177807077 818576324578780954292 22461051919484 22461056653262 p0307
      820877292527274283099 820878019146151644628 22464144778832 22464149516706 = true := by decide +kernel

end Psi094.Billion.Chunks.C0307
