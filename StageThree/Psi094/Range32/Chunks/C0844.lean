import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0844
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2843738112,2845835264]. -/
theorem ok :
    finalOK (runWide bank 1356 ⟨3126722834111793386537,3126724466939948876911,23934589704918,23934598538793,p0844,true⟩)
      3129026326075221215208 3129027959872509593893 23935400253097 23935409091068 = true := by decide +kernel

end Psi094.Range32.Chunks.C0844
