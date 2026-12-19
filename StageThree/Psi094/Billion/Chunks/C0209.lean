import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0209

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (538968064, 541065216]. -/
theorem ok :
    checkFast (trim 541065216 ps) 2056 8
      592595247528355769963 592595879936257747250 22105864009514 22105868341884 p0209
      594903565608029157429 594904198920712116402 22110133961318 22110138297784 = true := by decide +kernel

end Psi094.Billion.Chunks.C0209
