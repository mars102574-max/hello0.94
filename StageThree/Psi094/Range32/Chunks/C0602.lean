import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0602
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2336227328,2338324480]. -/
theorem ok :
    finalOK (runWide bank 1114 ⟨2568716127998543242634,2568717532597936851024,23718445990880,23718453833523,p0602,true⟩)
      2571020561225684560296 2571021966725026132244 23719432540300 23719440387039 = true := by decide +kernel

end Psi094.Range32.Chunks.C0602
