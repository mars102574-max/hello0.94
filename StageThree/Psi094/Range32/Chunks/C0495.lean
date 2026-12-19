import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0495
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2111832064,2113929216]. -/
theorem ok :
    finalOK (runWide bank 1007 ⟨2321991705570548803158,2321993017893706595324,23607415849223,23607423253594,p0495,true⟩)
      2324301563548752776657 2324302876716424302030 23608507173957 23608514582424 = true := by decide +kernel

end Psi094.Range32.Chunks.C0495
