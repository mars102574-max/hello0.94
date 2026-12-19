import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0195
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1482686464,1484783616]. -/
theorem ok :
    finalOK (runWide bank 707 ⟨1630224845764890673253,1630225918300206952330,23218518896477,23218525072047,p0195,true⟩)
      1632529987684019880802 1632531060983299802469 23220072974265 23220079153931 = true := by decide +kernel

end Psi094.Range32.Chunks.C0195
