import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0601
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2334130176,2336227328]. -/
theorem ok :
    finalOK (runWide bank 1113 ⟨2566409569072054246670,2566410972801259218554,23717458555469,23717466394016,p0601,true⟩)
      2568716127998543242634 2568717532597936851024 23718445990880 23718453833523 = true := by decide +kernel

end Psi094.Range32.Chunks.C0601
