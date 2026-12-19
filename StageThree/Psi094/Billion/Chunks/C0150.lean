import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0150

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (415236096, 417333248]. -/
theorem ok :
    checkFast (trim 417333248 ps) 1584 8
      456559210295391400852 456559785889630749915 21819101543729 21819105634435 p0150
      458866273273570248835 458866849877325174653 21824640654601 21824644749403 = true := by decide +kernel

end Psi094.Billion.Chunks.C0150
