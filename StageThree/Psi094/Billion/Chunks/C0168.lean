import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0168

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (452984832, 455081984]. -/
theorem ok :
    checkFast (trim 455081984 ps) 1728 8
      498063265742865863532 498063859253167332162 21914771527441 21914775691875 p0168
      500368667073645083210 500369261570353263754 21919850109756 21919854278286 = true := by decide +kernel

end Psi094.Billion.Chunks.C0168
