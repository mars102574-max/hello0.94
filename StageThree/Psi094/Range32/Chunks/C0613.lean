import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0613
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2359296000,2361393152]. -/
theorem ok :
    finalOK (runWide bank 1125 ⟨2594071542617339445326,2594072957016654845388,23729249652292,23729257539991,p0613,true⟩)
      2596373991538779204216 2596375406826067887144 23730226559706 23730234451501 = true := by decide +kernel

end Psi094.Range32.Chunks.C0613
