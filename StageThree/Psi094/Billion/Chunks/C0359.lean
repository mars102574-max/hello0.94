import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0359

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (853540864, 855638016]. -/
theorem ok :
    checkFast (trim 855638016 ps) 3256 8
      938483587466218792683 938484369539106391898 22611349989877 22611354936647 p0359
      940791258394640068902 940792041657814653509 22614048176879 22614053127745 = true := by decide +kernel

end Psi094.Billion.Chunks.C0359
