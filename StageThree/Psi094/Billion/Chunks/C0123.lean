import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0123

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (358612992, 360710144]. -/
theorem ok :
    checkFast (trim 360710144 ps) 1368 8
      394295437224777001685 394295984426558506177 21657909373964 21657913354078 p0123
      396595630401644278615 396596178691796233527 21664320536931 21664324521141 = true := by decide +kernel

end Psi094.Billion.Chunks.C0123
