import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0281

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (689963008, 692060160]. -/
theorem ok :
    checkFast (trim 692060160 ps) 2632 8
      758626211039269228435 758626911092050563390 22377423075932 22377427703214 p0281
      760933785825889298343 760934486765636121671 22380759986117 22380764617495 = true := by decide +kernel

end Psi094.Billion.Chunks.C0281
