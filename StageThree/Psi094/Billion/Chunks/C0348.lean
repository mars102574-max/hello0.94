import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0348

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (830472192, 832569344]. -/
theorem ok :
    checkFast (trim 832569344 ps) 3168 8
      913116534195083512808 913117303658742566669 22581224524482 22581229426196 p0348
      915420682960768495594 915421453384724314497 22583997566924 22584002472734 = true := by decide +kernel

end Psi094.Billion.Chunks.C0348
