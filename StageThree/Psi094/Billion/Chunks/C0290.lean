import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0290

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (708837376, 710934528]. -/
theorem ok :
    checkFast (trim 710934528 ps) 2704 8
      779382338088370968705 779383046680975574022 22407096838422 22407101502568 p0290
      781685170013957223472 781685879580670965231 22410345026786 22410349695028 = true := by decide +kernel

end Psi094.Billion.Chunks.C0290
