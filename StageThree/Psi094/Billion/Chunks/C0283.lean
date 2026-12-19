import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0283

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (694157312, 696254464]. -/
theorem ok :
    checkFast (trim 696254464 ps) 2648 8
      763237877229942704063 763238579129900058879 22384086799710 22384091435184 p0283
      765550559728371123461 765551262555319539812 22387403577613 22387408217183 = true := by decide +kernel

end Psi094.Billion.Chunks.C0283
