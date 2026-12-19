import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0724
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2592079872,2594177024]. -/
theorem ok :
    finalOK (runWide bank 1236 ⟨2850052456800245133437,2850053972748638222004,23832710512172,23832718854527,p0724,true⟩)
      2852354882496250659690 2852356399386480999616 23833599722812 23833608069263 = true := by decide +kernel

end Psi094.Range32.Chunks.C0724
