import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0907
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2975858688,2977955840]. -/
theorem ok :
    finalOK (runWide bank 1419 ⟨3271991211578912543089,3271992908986517748011,23984521912232,23984531004155,p0907,true⟩)
      3274298583784446613737 3274300282247216650441 23985296486671 23985305582690 = true := by decide +kernel

end Psi094.Range32.Chunks.C0907
