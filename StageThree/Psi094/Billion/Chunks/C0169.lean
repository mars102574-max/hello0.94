import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0169

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (455081984, 457179136]. -/
theorem ok :
    checkFast (trim 457179136 ps) 1736 8
      500368667073645083210 500369261570353263754 21919850109756 21919854278286 p0169
      502679175557412671146 502679771023334544973 21924905342065 21924909514691 = true := by decide +kernel

end Psi094.Billion.Chunks.C0169
