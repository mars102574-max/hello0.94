import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0406

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (952107008, 954204160]. -/
theorem ok :
    checkFast (trim 954204160 ps) 3632 8
      1046842072001309515783 1046842911426734361098 22731508941160 22731514080442 p0406
      1049150874816796616271 1049151715676230423767 22733928107626 22733933251004 = true := by decide +kernel

end Psi094.Billion.Chunks.C0406
