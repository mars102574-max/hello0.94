import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0604
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2340421632,2342518784]. -/
theorem ok :
    finalOK (runWide bank 1116 ⟨2573326505477444090564,2573327911847511922624,23720418205316,23720426056151,p0604,true⟩)
      2575632699777088993563 2575634107032519572884 23721402987512 23721410842443 = true := by decide +kernel

end Psi094.Range32.Chunks.C0604
