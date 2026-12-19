import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0220

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (562036736, 564133888]. -/
theorem ok :
    checkFast (trim 564133888 ps) 2144 8
      617962463759977873084 617963106370169816965 22151945505281 22151949882707 p0220
      620269381054425523994 620270024581681407972 22156040523100 22156044904622 = true := by decide +kernel

end Psi094.Billion.Chunks.C0220
