import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0586
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2302672896,2304770048]. -/
theorem ok :
    finalOK (runWide bank 1098 ⟨2531830794003806289699,2531832184592920258633,23702539611743,23702547388850,p0586,true⟩)
      2534137384194083066067 2534138775635320916509 23703540530614 23703548311817 = true := by decide +kernel

end Psi094.Range32.Chunks.C0586
