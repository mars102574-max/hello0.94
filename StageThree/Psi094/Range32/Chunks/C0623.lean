import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0623
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2380267520,2382364672]. -/
theorem ok :
    finalOK (runWide bank 1135 ⟨2617128837568301515168,2617130260880055391319,23738979885796,23738987814455,p0623,true⟩)
      2619432918702757618692 2619434342907543746530 23739948189861 23739956122616 = true := by decide +kernel

end Psi094.Range32.Chunks.C0623
