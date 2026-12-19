import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0358
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1824522240,1826619392]. -/
theorem ok :
    finalOK (runWide bank 870 ⟨2006088600437801757753,2006089800301322748099,23446626085285,23446632928504,p0358,true⟩)
      2008389772814534579505 2008390973477949393354 23447889164129 23447896011444 = true := by decide +kernel

end Psi094.Range32.Chunks.C0358
