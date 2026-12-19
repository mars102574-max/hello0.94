import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0515
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2153775104,2155872256]. -/
theorem ok :
    finalOK (runWide bank 1027 ⟨2368097754947665319942,2368099084170416359652,23629039153263,23629046639554,p0515,true⟩)
      2370405265543330430416 2370406595607648082829 23630109235610 23630116725997 = true := by decide +kernel

end Psi094.Range32.Chunks.C0515
