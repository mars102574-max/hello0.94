import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0612
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2357198848,2359296000]. -/
theorem ok :
    finalOK (runWide bank 1124 ⟨2591767074054148145611,2591768487559763748187,23728271876124,23728279759727,p0612,true⟩)
      2594071542617339445326 2594072957016654845388 23729249652292 23729257539991 = true := by decide +kernel

end Psi094.Range32.Chunks.C0612
