import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0204
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1501560832,1503657984]. -/
theorem ok :
    finalOK (runWide bank 716 ⟨1650996139890180157565,1650997219322010176331,23232427147273,23232433359707,p0204,true⟩)
      1653295703380773352506 1653296783576329208360 23233961704132 23233967920662 = true := by decide +kernel

end Psi094.Range32.Chunks.C0204
