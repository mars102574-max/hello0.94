import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0115
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1314914304,1317011456]. -/
theorem ok :
    finalOK (runWide bank 627 ⟨1445762040370049431506,1445763052112262789256,23086485194303,23086491042193,p0115,true⟩)
      1448060860591763808584 1448061873086934070695 23088237402206 23088243254192 = true := by decide +kernel

end Psi094.Range32.Chunks.C0115
