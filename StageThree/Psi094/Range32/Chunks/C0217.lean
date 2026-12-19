import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0217
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1528823808,1530920960]. -/
theorem ok :
    finalOK (runWide bank 729 ⟨1680971206193169136744,1680972295621529410924,23252211252999,23252217518682,p0217,true⟩)
      1683283457537571824698 1683284547737079642628 23253718464334 23253724734113 = true := by decide +kernel

end Psi094.Range32.Chunks.C0217
