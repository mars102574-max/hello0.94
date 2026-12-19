import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0541
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2208301056,2210398208]. -/
theorem ok :
    finalOK (runWide bank 1053 ⟨2428042067692260546963,2428043419123949178132,23656528322101,23656535914888,p0541,true⟩)
      2430346406240651797363 2430347758530927219989 23657571995119 23657579592002 = true := by decide +kernel

end Psi094.Range32.Chunks.C0541
