import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0255
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1608515584,1610612736]. -/
theorem ok :
    finalOK (runWide bank 767 ⟨1768590092470991293176,1768591211254209314280,23308080752816,23308087174147,p0255,true⟩)
      1770892092507542963924 1770893212066082617495 23309513339816 23309519765243 = true := by decide +kernel

end Psi094.Range32.Chunks.C0255
