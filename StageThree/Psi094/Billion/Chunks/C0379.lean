import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0379

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (895483904, 897581056]. -/
theorem ok :
    checkFast (trim 897581056 ps) 3416 8
      984583119808968693318 984583925021405786911 22664094431163 22664099459853 p0379
      986886324482648156096 986887130852673779200 22666666387687 22666671420473 = true := by decide +kernel

end Psi094.Billion.Chunks.C0379
