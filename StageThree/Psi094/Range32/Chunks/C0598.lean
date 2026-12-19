import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0598
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2327838720,2329935872]. -/
theorem ok :
    finalOK (runWide bank 1110 ⟨2559500832309225331566,2559502233406269375271,23714490917323,23714498743582,p0598,true⟩)
      2561799371779224129262 2561800773742455797069 23715481020289 23715488850644 = true := by decide +kernel

end Psi094.Range32.Chunks.C0598
