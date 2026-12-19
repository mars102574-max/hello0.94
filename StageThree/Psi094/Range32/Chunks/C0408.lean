import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0408
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1929379840,1931476992]. -/
theorem ok :
    finalOK (runWide bank 920 ⟨2121355904629013401971,2121357144789695166242,23508067204576,23508074252595,p0408,true⟩)
      2123667276441373363241 2123668517417320514365 23509261674932 23509268727047 = true := by decide +kernel

end Psi094.Range32.Chunks.C0408
