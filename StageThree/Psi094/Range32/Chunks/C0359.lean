import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0359
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1826619392,1828716544]. -/
theorem ok :
    finalOK (runWide bank 871 ⟨2008389772814534579505,2008390973477949393354,23447889164129,23447896011444,p0359,true⟩)
      2010699358115844190000 2010700559579967261066 23449150793656 23449157645067 = true := by decide +kernel

end Psi094.Range32.Chunks.C0359
