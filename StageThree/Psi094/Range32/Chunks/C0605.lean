import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0605
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2342518784,2344615936]. -/
theorem ok :
    finalOK (runWide bank 1117 ⟨2575632699777088993563,2575634107032519572884,23721402987512,23721410842443,p0605,true⟩)
      2577936368458314812095 2577937776612858602690 23722386888470 23722394747497 = true := by decide +kernel

end Psi094.Range32.Chunks.C0605
