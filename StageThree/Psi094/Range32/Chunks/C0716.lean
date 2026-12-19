import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0716
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2575302656,2577399808]. -/
theorem ok :
    finalOK (runWide bank 1228 ⟨2831599528603303830065,2831601037044769989699,23825570818831,23825579128418,p0716,true⟩)
      2833907745578589412970 2833909254959902576614 23826465820037 23826474133720 = true := by decide +kernel

end Psi094.Range32.Chunks.C0716
