import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0655
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2447376384,2449473536]. -/
theorem ok :
    finalOK (runWide bank 1167 ⟨2690915141828631655719,2690916594000037501237,23769550310908,23769558370639,p0655,true⟩)
      2693215509293422169969 2693216962371195817076 23770492074644 23770500138471 = true := by decide +kernel

end Psi094.Range32.Chunks.C0655
