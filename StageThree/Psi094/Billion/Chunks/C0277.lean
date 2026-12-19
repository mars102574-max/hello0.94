import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0277

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (681574400, 683671552]. -/
theorem ok :
    checkFast (trim 683671552 ps) 2600 8
      749397449344191375884 749398145281493715214 22363973231220 22363977842118 p0277
      751698574139478940283 751699271062019497983 22367351148197 22367355763191 = true := by decide +kernel

end Psi094.Billion.Chunks.C0277
