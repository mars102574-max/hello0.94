import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0589
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2308964352,2311061504]. -/
theorem ok :
    finalOK (runWide bank 1101 ⟨2538743942755319283920,2538745335952846486633,23705539638982,23705547428377,p0589,true⟩)
      2541051950821973485463 2541053344886055388064 23706537831784 23706545625275 = true := by decide +kernel

end Psi094.Range32.Chunks.C0589
