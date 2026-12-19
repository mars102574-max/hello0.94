import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0676
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2491416576,2493513728]. -/
theorem ok :
    finalOK (runWide bank 1188 ⟨2739331255414489146576,2739332726805248869624,23789159909596,23789168055343,p0676,true⟩)
      2741636743396781008209 2741638215726634278342 23790085032947 23790093182790 = true := by decide +kernel

end Psi094.Range32.Chunks.C0676
