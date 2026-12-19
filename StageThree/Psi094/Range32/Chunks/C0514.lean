import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0514
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2151677952,2153775104]. -/
theorem ok :
    finalOK (runWide bank 1026 ⟨2365790033876939952995,2365791362257072618674,23627968028453,23627975510648,p0514,true⟩)
      2368097754947665319942 2368099084170416359652 23629039153263 23629046639554 = true := by decide +kernel

end Psi094.Range32.Chunks.C0514
