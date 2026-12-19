import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0824
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2801795072,2803892224]. -/
theorem ok :
    finalOK (runWide bank 1336 ⟨3080601957571365908105,3080603570315826242834,23918251981131,23918260733086,p0824,true⟩)
      3082912356849975373349 3082913970596628849435 23919074658766 23919083414817 = true := by decide +kernel

end Psi094.Range32.Chunks.C0824
