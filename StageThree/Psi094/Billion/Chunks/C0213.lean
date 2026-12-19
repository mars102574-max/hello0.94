import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0213

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (547356672, 549453824]. -/
theorem ok :
    checkFast (trim 549453824 ps) 2088 8
      601815050643796679236 601815686721344367778 22122845214704 22122849563458 p0213
      604121874949217294293 604122511936476371197 22127049851324 22127054204174 = true := by decide +kernel

end Psi094.Billion.Chunks.C0213
