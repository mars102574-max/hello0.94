import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0825
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2803892224,2805989376]. -/
theorem ok :
    finalOK (runWide bank 1337 ⟨3082912356849975373349,3082913970596628849435,23919074658766,23919083414817,p0825,true⟩)
      3085221436345141872833 3085223051133701304150 23919896721315 23919905481462 = true := by decide +kernel

end Psi094.Range32.Chunks.C0825
