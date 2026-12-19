import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0022
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1119879168,1121976320]. -/
theorem ok :
    finalOK (runWide bank 534 ⟨1231337532568633673534,1231338474268907279111,22909958015185,22909963482147,p0022,true⟩)
      1233645501300322546012 1233646443753873427539 22912015098535 22912020569593 = true := by decide +kernel

end Psi094.Range32.Chunks.C0022
