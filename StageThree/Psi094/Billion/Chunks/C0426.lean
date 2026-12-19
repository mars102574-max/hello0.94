import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0426

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (994050048, 996147200]. -/
theorem ok :
    checkFast (trim 996147200 ps) 3792 8
      1092967675974597160870 1092968542926427017224 22778908981125 22778914202327 p0426
      1095276139270429420031 1095277007786090428623 22781226180240 22781231405538 = true := by decide +kernel

end Psi094.Billion.Chunks.C0426
