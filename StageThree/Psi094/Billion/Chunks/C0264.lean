import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0264

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (654311424, 656408576]. -/
theorem ok :
    checkFast (trim 656408576 ps) 2496 8
      719428703232178586075 719429386847984340787 22319089003384 22319093561034 p0264
      721731087725922895118 721731772303873902932 22322607441411 22322612003157 = true := by decide +kernel

end Psi094.Billion.Chunks.C0264
