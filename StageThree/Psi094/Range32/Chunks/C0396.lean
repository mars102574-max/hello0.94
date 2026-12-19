import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0396
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1904214016,1906311168]. -/
theorem ok :
    finalOK (runWide bank 908 ⟨2093699595166193420831,2093700825602285715898,23493631418984,23493638417851,p0396,true⟩)
      2096008150550843426505 2096009381801012855681 23494841666650 23494848669613 = true := by decide +kernel

end Psi094.Range32.Chunks.C0396
