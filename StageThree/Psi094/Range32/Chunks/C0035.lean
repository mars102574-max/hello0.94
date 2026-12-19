import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0035
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1147142144,1149239296]. -/
theorem ok :
    finalOK (runWide bank 547 ⟨1261284800864132933343,1261285752336563540132,22936404505506,22936410025716,p0035,true⟩)
      1263592980833163331699 1263593933058637772179 22938412744695 22938418269001 = true := by decide +kernel

end Psi094.Range32.Chunks.C0035
