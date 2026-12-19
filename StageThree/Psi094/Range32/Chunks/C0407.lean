import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0407
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1927282688,1929379840]. -/
theorem ok :
    finalOK (runWide bank 919 ⟨2119049857254939451138,2119051096606193772849,23506871435177,23506878479100,p0407,true⟩)
      2121355904629013401971 2121357144789695166242 23508067204576 23508074252595 = true := by decide +kernel

end Psi094.Range32.Chunks.C0407
