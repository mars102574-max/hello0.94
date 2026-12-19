import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0609
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2350907392,2353004544]. -/
theorem ok :
    finalOK (runWide bank 1121 ⟨2584851328119850302831,2584852738933266323014,23725333319647,23725341190962,p0609,true⟩)
      2587159862639843387775 2587161274356205285615 23726313711345 23726321586756 = true := by decide +kernel

end Psi094.Range32.Chunks.C0609
