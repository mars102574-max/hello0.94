import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0020
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1115684864,1117782016]. -/
theorem ok :
    finalOK (runWide bank 532 ⟨1226728761468269927150,1226729701664211230269,22905832266534,22905837725304,p0020,true⟩)
      1229028770947695100596 1229029711894388398966 22907897076022 22907902538888 = true := by decide +kernel

end Psi094.Range32.Chunks.C0020
