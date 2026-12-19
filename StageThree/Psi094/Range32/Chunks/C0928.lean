import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0928
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (3019898880,3021996032]. -/
theorem ok :
    finalOK (runWide bank 1440 ⟨3320401995371081554824,3320403714678901424730,24000674476400,24000683654339,p0928,true⟩)
      3322706780718171196264 3322708501036921502310 24001437758840 24001446940875 = true := by decide +kernel

end Psi094.Range32.Chunks.C0928
