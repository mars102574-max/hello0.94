import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0167

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (450887680, 452984832]. -/
theorem ok :
    checkFast (trim 452984832 ps) 1720 8
      495757048732029904268 495757641271170652153 21909669378434 21909673538772 p0167
      498063265742865863532 498063859253167332162 21914771527441 21914775691875 = true := by decide +kernel

end Psi094.Billion.Chunks.C0167
