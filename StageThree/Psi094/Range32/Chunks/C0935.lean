import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0935
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (3034578944,3036676096]. -/
theorem ok :
    finalOK (runWide bank 1447 ⟨3336538814591731013512,3336540541347572767573,24006006359468,24006015566079,p0935,true⟩)
      3338841951192493273284 3338843678962292421552 24006765950699 24006775161406 = true := by decide +kernel

end Psi094.Range32.Chunks.C0935
