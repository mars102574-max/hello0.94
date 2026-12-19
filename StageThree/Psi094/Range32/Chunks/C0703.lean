import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0703
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2548039680,2550136832]. -/
theorem ok :
    finalOK (runWide bank 1215 ⟨2801600390082609475259,2801601886475286227819,23813869016842,23813877273181,p0703,true⟩)
      2803914272904473067197 2803915770208945678991 23814773590284 23814781850719 = true := by decide +kernel

end Psi094.Range32.Chunks.C0703
