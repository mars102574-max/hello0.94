import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0501
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2124414976,2126512128]. -/
theorem ok :
    finalOK (runWide bank 1013 ⟨2335825956042984012217,2335827273416784512897,23613947608472,23613955037419,p0501,true⟩)
      2338126774761316039131 2338128092984933256332 23615032472468 23615039905511 = true := by decide +kernel

end Psi094.Range32.Chunks.C0501
