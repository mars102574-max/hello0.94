import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0212

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (545259520, 547356672]. -/
theorem ok :
    checkFast (trim 547356672 ps) 2080 8
      599507515069916918539 599508150236884875788 22118624437338 22118628781996 p0212
      601815050643796679236 601815686721344367778 22122845214704 22122849563458 = true := by decide +kernel

end Psi094.Billion.Chunks.C0212
