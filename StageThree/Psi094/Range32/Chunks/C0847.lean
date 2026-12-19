import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0847
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2850029568,2852126720]. -/
theorem ok :
    finalOK (runWide bank 1359 ⟨3133642902764505097383,3133644538591364471013,23937019559058,23937028405221,p0847,true⟩)
      3135946867831619514134 3135948504629339067079 23937828318597 23937837168856 = true := by decide +kernel

end Psi094.Range32.Chunks.C0847
