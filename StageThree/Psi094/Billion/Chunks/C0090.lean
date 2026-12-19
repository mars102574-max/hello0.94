import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0090

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (289406976, 291504128]. -/
theorem ok :
    checkFast (trim 291504128 ps) 1104 8
      318203940486357381761 318204449194123116634 21422163295153 21422167140099 p0090
      320509510014268366955 320510019970189136667 21430102039526 21430105888568 = true := by decide +kernel

end Psi094.Billion.Chunks.C0090
