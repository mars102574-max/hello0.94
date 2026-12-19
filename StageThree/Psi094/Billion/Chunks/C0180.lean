import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0180

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (478150656, 480247808]. -/
theorem ok :
    checkFast (trim 480247808 ps) 1824 8
      525736878781843589317 525737483885613480006 21974219040746 21974223254332 p0180
      528047852832655742984 528048458887858875179 21979030912996 21979035130678 = true := by decide +kernel

end Psi094.Billion.Chunks.C0180
