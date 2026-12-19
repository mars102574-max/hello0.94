import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0337

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (807403520, 809500672]. -/
theorem ok :
    checkFast (trim 809500672 ps) 3080 8
      887756452496845117538 887757209188919733288 22550250340946 22550255197604 p0337
      890063398938182602754 890064156734229100036 22553102510767 22553107371521 = true := by decide +kernel

end Psi094.Billion.Chunks.C0337
