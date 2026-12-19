import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0748
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2642411520,2644508672]. -/
theorem ok :
    finalOK (runWide bank 1260 ⟨2905375846303105979059,2905377384867602388678,23853855565075,23853864005734,p0748,true⟩)
      2907674731972082624080 2907676271547595918284 23854727845031 23854736289786 = true := by decide +kernel

end Psi094.Range32.Chunks.C0748
