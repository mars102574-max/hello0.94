import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0542
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2210398208,2212495360]. -/
theorem ok :
    finalOK (runWide bank 1054 ⟨2430346406240651797363,2430347758530927219989,23657571995119,23657579592002,p0542,true⟩)
      2432650393043256182415 2432651746184067390907 23658614678400 23658622279379 = true := by decide +kernel

end Psi094.Range32.Chunks.C0542
