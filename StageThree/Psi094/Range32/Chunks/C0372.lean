import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0372
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1853882368,1855979520]. -/
theorem ok :
    finalOK (runWide bank 884 ⟨2038359163895583333037,2038360374983312231830,23464178499012,23464185399575,p0372,true⟩)
      2040671713778780273825 2040672925671781638516 23465421585602 23465428490261 = true := by decide +kernel

end Psi094.Range32.Chunks.C0372
