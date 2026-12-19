import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0179

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (476053504, 478150656]. -/
theorem ok :
    checkFast (trim 478150656 ps) 1816 8
      523425774505035386385 523426378649028289318 21969386017243 21969390226733 p0179
      525736878781843589317 525737483885613480006 21974219040746 21974223254332 = true := by decide +kernel

end Psi094.Billion.Chunks.C0179
