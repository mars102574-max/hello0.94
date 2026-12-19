import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0547
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2220883968,2222981120]. -/
theorem ok :
    finalOK (runWide bank 1059 ⟨2441876018033095312786,2441877374626967105465,23662775551601,23662783168964,p0547,true⟩)
      2444180562573420665548 2444181920048697124032 23663813314226 23663820935685 = true := by decide +kernel

end Psi094.Range32.Chunks.C0547
