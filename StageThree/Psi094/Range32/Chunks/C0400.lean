import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0400
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1912602624,1914699776]. -/
theorem ok :
    finalOK (runWide bank 912 ⟨2102920079062961976849,2102921312738900674545,23498464437271,23498471452522,p0400,true⟩)
      2105224996803549784685 2105226231286669055792 23499669379726 23499676399073 = true := by decide +kernel

end Psi094.Range32.Chunks.C0400
