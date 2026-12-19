import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0683
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2506096640,2508193792]. -/
theorem ok :
    finalOK (runWide bank 1195 ⟨2755466851829748246488,2755468329700800915400,23795619486053,23795627660472,p0683,true⟩)
      2757774714564810438657 2757776193358718014478 23796539192522 23796547371037 = true := by decide +kernel

end Psi094.Range32.Chunks.C0683
