import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0177
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1444937728,1447034880]. -/
theorem ok :
    finalOK (runWide bank 689 ⟨1588712632093248956792,1588713690885586631779,23190163201613,23190169303455,p0177,true⟩)
      1591023182154733287709 1591024241710544549307 23191757850095 23191763956033 = true := by decide +kernel

end Psi094.Range32.Chunks.C0177
