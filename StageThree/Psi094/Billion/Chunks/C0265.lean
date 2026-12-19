import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0265

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (656408576, 658505728]. -/
theorem ok :
    checkFast (trim 658505728 ps) 2504 8
      721731087725922895118 721731772303873902932 22322607441411 22322612003157 p0265
      724037629328949938799 724038314872196283669 22326114656294 22326119222136 = true := by decide +kernel

end Psi094.Billion.Chunks.C0265
