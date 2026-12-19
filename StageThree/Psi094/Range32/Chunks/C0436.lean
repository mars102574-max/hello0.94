import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0436
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1988100096,1990197248]. -/
theorem ok :
    finalOK (runWide bank 948 ⟨2185932103376589425936,2185933366606718998164,23541031423745,23541038586452,p0436,true⟩)
      2188238145409079376541 2188239409451930083322 23542190632886 23542197799689 = true := by decide +kernel

end Psi094.Range32.Chunks.C0436
