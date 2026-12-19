import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0005
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1084227584,1086324736]. -/
theorem ok :
    finalOK (runWide bank 517 ⟨1192131432583702672484,1192132361481202414917,22874385582456,22874390979786,p0005,true⟩)
      1194437506393695820133 1194438436044659003588 22876510241687 22876515643113 = true := by decide +kernel

end Psi094.Range32.Chunks.C0005
