import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0336

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (805306368, 807403520]. -/
theorem ok :
    checkFast (trim 807403520 ps) 3072 8
      885445412847558697573 885446168358187054091 22547390753227 22547395605789 p0336
      887756452496845117538 887757209188919733288 22550250340946 22550255197604 = true := by decide +kernel

end Psi094.Billion.Chunks.C0336
