import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0229
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1553989632,1556086784]. -/
theorem ok :
    finalOK (runWide bank 741 ⟨1708645041558230052023,1708646140222869130549,23270162843213,23270169158048,p0229,true⟩)
      1710948721355378974919 1710949820789639256974 23271645662659 23271651981590 = true := by decide +kernel

end Psi094.Range32.Chunks.C0229
