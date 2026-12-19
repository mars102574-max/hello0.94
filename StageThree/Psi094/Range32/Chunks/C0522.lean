import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0522
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2168455168,2170552320]. -/
theorem ok :
    finalOK (runWide bank 1034 ⟨2384238150079769127885,2384239485263269468008,23636507951105,23636515466068,p0522,true⟩)
      2386544640586548111135 2386545976630826254323 23637570792662 23637578311721 = true := by decide +kernel

end Psi094.Range32.Chunks.C0522
