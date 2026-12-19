import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0284

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (696254464, 698351616]. -/
theorem ok :
    checkFast (trim 698351616 ps) 2656 8
      765550559728371123461 765551262555319539812 22387403577613 22387408217183 p0284
      767849520121399782867 767850224066379283913 22390710380209 22390715023875 = true := by decide +kernel

end Psi094.Billion.Chunks.C0284
