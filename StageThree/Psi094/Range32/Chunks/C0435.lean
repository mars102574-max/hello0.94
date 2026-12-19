import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0435
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1986002944,1988100096]. -/
theorem ok :
    finalOK (runWide bank 947 ⟨2183624244667634131226,2183625507075363108648,23539870991164,23539878149775,p0435,true⟩)
      2185932103376589425936 2185933366606718998164 23541031423745 23541038586452 = true := by decide +kernel

end Psi094.Range32.Chunks.C0435
