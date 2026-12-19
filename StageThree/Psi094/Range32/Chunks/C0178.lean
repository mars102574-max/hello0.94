import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0178
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1447034880,1449132032]. -/
theorem ok :
    finalOK (runWide bank 690 ⟨1591023182154733287709,1591024241710544549307,23191757850095,23191763956033,p0178,true⟩)
      1593331189158223390607 1593332249476982311410 23193350189153 23193356299187 = true := by decide +kernel

end Psi094.Range32.Chunks.C0178
