import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0228

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (578813952, 580911104]. -/
theorem ok :
    checkFast (trim 580911104 ps) 2208 8
      636406256338814925424 636406906427965040727 22184286396711 22184290806905 p0228
      638715093001114794638 638715744033821195587 22188262933280 22188267347570 = true := by decide +kernel

end Psi094.Billion.Chunks.C0228
