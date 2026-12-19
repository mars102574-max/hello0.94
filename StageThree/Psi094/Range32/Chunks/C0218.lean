import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0218
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1530920960,1533018112]. -/
theorem ok :
    finalOK (runWide bank 730 ⟨1683283457537571824698,1683284547737079642628,23253718464334,23253724734113,p0218,true⟩)
      1685584239465063452111 1685585330431373120258 23255223612400 23255229886275 = true := by decide +kernel

end Psi094.Range32.Chunks.C0218
