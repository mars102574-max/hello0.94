import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0909
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2980052992,2982150144]. -/
theorem ok :
    finalOK (runWide bank 1421 ⟨3276602644399438282204,3276604343978083403122,23986070515827,23986079615942,p0909,true⟩)
      3278908306486393959368 3278910007066747536130 23986844000466 23986853104677 = true := by decide +kernel

end Psi094.Range32.Chunks.C0909
