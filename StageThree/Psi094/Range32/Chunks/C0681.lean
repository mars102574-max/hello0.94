import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0681
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2501902336,2503999488]. -/
theorem ok :
    finalOK (runWide bank 1193 ⟨2750852583722197191768,2750854059707247293656,23793777761962,23793785928189,p0681,true⟩)
      2753153783973365739119 2753155260898828705325 23794699009628 23794707179951 = true := by decide +kernel

end Psi094.Range32.Chunks.C0681
