import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0151

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (417333248, 419430400]. -/
theorem ok :
    checkFast (trim 419430400 ps) 1592 8
      458866273273570248835 458866849877325174653 21824640654601 21824644749403 p0151
      461167310605045612002 461167888264269212848 21830152000239 21830156099137 = true := by decide +kernel

end Psi094.Billion.Chunks.C0151
