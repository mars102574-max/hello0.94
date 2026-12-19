import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0111
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1306525696,1308622848]. -/
theorem ok :
    finalOK (runWide bank 623 ⟨1436533319478925469672,1436534328199260031424,23079448304708,23079454136214,p0111,true⟩)
      1438843683722537010724 1438844693199257533443 23081211753768 23081217589370 = true := by decide +kernel

end Psi094.Range32.Chunks.C0111
