import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0196

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (511705088, 513802240]. -/
theorem ok :
    checkFast (trim 513802240 ps) 1952 8
      562613138595175475245 562613758815910637170 22048790741708 22048795020830 p0196
      564920746371224211587 564921367528712437162 22053287726273 22053292009491 = true := by decide +kernel

end Psi094.Billion.Chunks.C0196
