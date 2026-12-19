import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0030
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1136656384,1138753536]. -/
theorem ok :
    finalOK (runWide bank 542 ⟨1249768039850877689837,1249768987565720456902,22926307917922,22926313417652,p0030,true⟩)
      1252073313415875791604 1252074261882906309250 22928334666281 22928340170107 = true := by decide +kernel

end Psi094.Range32.Chunks.C0030
