import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0468
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2055208960,2057306112]. -/
theorem ok :
    finalOK (runWide bank 980 ⟨2259731105643894266712,2259732395364530476868,23577533023617,23577540317396,p0468,true⟩)
      2262034909351490123617 2262036199909856713905 23578654400228 23578661698103 = true := by decide +kernel

end Psi094.Range32.Chunks.C0468
