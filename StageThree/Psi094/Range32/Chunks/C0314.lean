import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0314
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1732247552,1734344704]. -/
theorem ok :
    finalOK (runWide bank 826 ⟨1904628673467539580985,1904629838373268637366,23389563228852,23389569891847,p0314,true⟩)
      1906933425639433349312 1906934591334553799149 23390893549835 23390900216926 = true := by decide +kernel

end Psi094.Range32.Chunks.C0314
