import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0459

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (1063256064, 1065353216]. -/
theorem ok :
    checkFast (trim 1065353216 ps) 4056 8
      1169055648039560080873 1169056565625122699972 22852910083602 22852915439972 p0459
      1171368547627308624926 1171369467297684806440 22855076607155 22855081967621 = true := by decide +kernel

end Psi094.Billion.Chunks.C0459
