import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0615
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2363490304,2365587456]. -/
theorem ok :
    finalOK (runWide bank 1127 ⟨2598682479842420472486,2598683896005349305234,23731202599915,23731210495806,p0615,true⟩)
      2600985735282384605532 2600987152334375100720 23732177774451 23732185674438 = true := by decide +kernel

end Psi094.Range32.Chunks.C0615
