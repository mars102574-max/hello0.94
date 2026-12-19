import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0062
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1203765248,1205862400]. -/
theorem ok :
    finalOK (runWide bank 574 ⟨1323543671842788010445,1323544643643763257267,22989379578135,22989385208937,p0062,true⟩)
      1325849395751097423109 1325850368304440363977 22991293435016 22991299069914 = true := by decide +kernel

end Psi094.Range32.Chunks.C0062
