import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0517
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2157969408,2160066560]. -/
theorem ok :
    finalOK (runWide bank 1029 ⟨2372707599134954624159,2372708930064324683803,23631178277522,23631185772005,p0517,true⟩)
      2375014999605837384451 2375016331385774781723 23632246281024 23632253779603 = true := by decide +kernel

end Psi094.Range32.Chunks.C0517
