import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0727
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2598371328,2600468480]. -/
theorem ok :
    finalOK (runWide bank 1239 ⟨2856969215425889089310,2856970734205170021013,23835375989580,23835384344223,p0727,true⟩)
      2859276856421109037834 2859278376145876072747 23836263048028 23836271406767 = true := by decide +kernel

end Psi094.Range32.Chunks.C0727
