import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0155
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1398800384,1400897536]. -/
theorem ok :
    finalOK (runWide bank 667 ⟨1537995084117317111746,1537996126178555771188,23154482755427,23154488767157,p0155,true⟩)
      1540300403167328809543 1540301445987658892628 23156129961787 23156135977613 = true := by decide +kernel

end Psi094.Range32.Chunks.C0155
