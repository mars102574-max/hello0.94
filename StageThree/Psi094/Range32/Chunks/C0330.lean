import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0330
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1765801984,1767899136]. -/
theorem ok :
    finalOK (runWide bank 842 ⟨1941525372949528740053,1941526550510825268480,23410657595513,23410664324044,p0330,true⟩)
      1943828273269596616048 1943829451621831606777 23411962652171 23411969384798 = true := by decide +kernel

end Psi094.Range32.Chunks.C0330
