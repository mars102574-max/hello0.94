import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0618
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2369781760,2371878912]. -/
theorem ok :
    finalOK (runWide bank 1130 ⟨2605602924975435400329,2605604343841475457489,23734125532643,23734133440822,p0618,true⟩)
      2607905158458709066601 2607906578184161971458 23735098119359 23735106031634 = true := by decide +kernel

end Psi094.Range32.Chunks.C0618
