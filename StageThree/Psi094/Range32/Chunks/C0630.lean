import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0630
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2394947584,2397044736]. -/
theorem ok :
    finalOK (runWide bank 1142 ⟨2633273157366419814392,2633274586927823039578,23745740174367,23745748131698,p0630,true⟩)
      2635572503880552439581 2635573934336352135995 23746702545696 23746710507123 = true := by decide +kernel

end Psi094.Range32.Chunks.C0630
