import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0425

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (991952896, 994050048]. -/
theorem ok :
    checkFast (trim 994050048 ps) 3784 8
      1090662898533964732437 1090663764128596301198 22776586888222 22776592105328 p0425
      1092967675974597160870 1092968542926427017224 22778908981125 22778914202327 = true := by decide +kernel

end Psi094.Billion.Chunks.C0425
