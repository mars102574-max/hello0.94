import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0199

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (517996544, 520093696]. -/
theorem ok :
    checkFast (trim 520093696 ps) 1976 8
      569534768182702849041 569535391223374383576 22062226890679 22062231182089 p0199
      571841788320853093236 571842412289839078139 22066669365960 22066673661466 = true := by decide +kernel

end Psi094.Billion.Chunks.C0199
