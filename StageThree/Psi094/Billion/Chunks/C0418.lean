import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0418

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (977272832, 979369984]. -/
theorem ok :
    checkFast (trim 979369984 ps) 3728 8
      1074520192122513572670 1074521048532218874503 22760193455119 22760198643553 p0418
      1076823312719971842606 1076824170449962286081 22762550391993 22762555584523 = true := by decide +kernel

end Psi094.Billion.Chunks.C0418
