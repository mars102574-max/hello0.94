import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0063
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1205862400,1207959552]. -/
theorem ok :
    finalOK (runWide bank 575 ⟨1325849395751097423109,1325850368304440363977,22991293435016,22991299069914,p0063,true⟩)
      1328157782956759214291 1328158756263361629869 22993203966350 22993209605344 = true := by decide +kernel

end Psi094.Range32.Chunks.C0063
