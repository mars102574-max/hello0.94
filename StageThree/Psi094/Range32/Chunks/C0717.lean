import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0717
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2577399808,2579496960]. -/
theorem ok :
    finalOK (runWide bank 1229 ⟨2833907745578589412970,2833909254959902576614,23826465820037,23826474133720,p0717,true⟩)
      2836209020242686688900 2836210530561630667081 23827360093303 23827368411082 = true := by decide +kernel

end Psi094.Range32.Chunks.C0717
