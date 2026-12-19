import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0113

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (337641472, 339738624]. -/
theorem ok :
    checkFast (trim 339738624 ps) 1288 8
      371237070356818742280 371237606421434256639 21591653712889 21591657652043 p0113
      373541274155984180940 373541811350823534436 21598461853803 21598465797053 = true := by decide +kernel

end Psi094.Billion.Chunks.C0113
