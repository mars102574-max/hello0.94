import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0050
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1178599424,1180696576]. -/
theorem ok :
    finalOK (runWide bank 562 ⟨1295886688742565575495,1295887651520293069221,22966149618207,22966155199857,p0050,true⟩)
      1298194253267366321604 1298195216797884570492 22968104304178 22968109889924 = true := by decide +kernel

end Psi094.Range32.Chunks.C0050
