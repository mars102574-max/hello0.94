import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0376

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (889192448, 891289600]. -/
theorem ok :
    checkFast (trim 891289600 ps) 3392 8
      977669959263806763310 977670760911141134912 22656342265589 22656347281991 p0376
      979972575359637924029 979973378149248242861 22658932398554 22658937419052 = true := by decide +kernel

end Psi094.Billion.Chunks.C0376
