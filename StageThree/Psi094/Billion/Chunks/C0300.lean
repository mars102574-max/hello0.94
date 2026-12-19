import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0300

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (729808896, 731906048]. -/
theorem ok :
    checkFast (trim 731906048 ps) 2784 8
      802434016997836534572 802434735746158394851 22439154821064 22439159526170 p0300
      804738960721650986670 804739680416928473875 22442309804141 22442314513343 = true := by decide +kernel

end Psi094.Billion.Chunks.C0300
