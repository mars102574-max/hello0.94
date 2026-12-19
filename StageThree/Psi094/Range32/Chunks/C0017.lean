import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0017
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1109393408,1111490560]. -/
theorem ok :
    finalOK (runWide bank 529 ⟨1219814096385842263651,1219815034324515230396,22899614470101,22899619916583,p0017,true⟩)
      1222119001261943699716 1222119939953083699477 22901690978262 22901696428840 = true := by decide +kernel

end Psi094.Range32.Chunks.C0017
