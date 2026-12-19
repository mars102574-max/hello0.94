import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0496
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2113929216,2116026368]. -/
theorem ok :
    finalOK (runWide bank 1008 ⟨2324301563548752776657,2324302876716424302030,23608507173957,23608514582424,p0496,true⟩)
      2326607128991506701830 2326608443001371137276 23609597416561 23609604829124 = true := by decide +kernel

end Psi094.Range32.Chunks.C0496
