import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0282

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (692060160, 694157312]. -/
theorem ok :
    checkFast (trim 694157312 ps) 2640 8
      760933785825889298343 760934486765636121671 22380759986117 22380764617495 p0282
      763237877229942704063 763238579129900058879 22384086799710 22384091435184 = true := by decide +kernel

end Psi094.Billion.Chunks.C0282
