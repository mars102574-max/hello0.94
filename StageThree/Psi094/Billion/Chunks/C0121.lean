import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0121

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (354418688, 356515840]. -/
theorem ok :
    checkFast (trim 356515840 ps) 1352 8
      389686550976845963299 389687095980562201895 21644973798297 21644977770219 p0121
      391991866060898103458 391992412168823840654 21651460609083 21651464585101 = true := by decide +kernel

end Psi094.Billion.Chunks.C0121
