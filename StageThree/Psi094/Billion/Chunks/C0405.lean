import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0405

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (950009856, 952107008]. -/
theorem ok :
    checkFast (trim 952107008 ps) 3624 8
      1044539095489878878949 1044539933321385201173 22729084440241 22729089575427 p0405
      1046842072001309515783 1046842911426734361098 22731508941160 22731514080442 = true := by decide +kernel

end Psi094.Billion.Chunks.C0405
