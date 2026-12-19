import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0091

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (291504128, 293601280]. -/
theorem ok :
    checkFast (trim 293601280 ps) 1112 8
      320509510014268366955 320510019970189136667 21430102039526 21430105888568 p0091
      322817120189382588636 322817631388567974349 21437983875114 21437987728252 = true := by decide +kernel

end Psi094.Billion.Chunks.C0091
