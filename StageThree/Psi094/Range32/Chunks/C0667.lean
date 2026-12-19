import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0667
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2472542208,2474639360]. -/
theorem ok :
    finalOK (runWide bank 1179 ⟨2718577593041717711830,2718579056104488687150,23780798583763,23780806692646,p0667,true⟩)
      2720893382779645574451 2720894846863571661661 23781730766151 23781738879130 = true := by decide +kernel

end Psi094.Range32.Chunks.C0667
