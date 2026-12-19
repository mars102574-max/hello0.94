import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0021
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1117782016,1119879168]. -/
theorem ok :
    finalOK (runWide bank 533 ⟨1229028770947695100596,1229029711894388398966,22907897076022,22907902538888,p0021,true⟩)
      1231337532568633673534 1231338474268907279111 22909958015185 22909963482147 = true := by decide +kernel

end Psi094.Range32.Chunks.C0021
