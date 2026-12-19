import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0038
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1153433600,1155530752]. -/
theorem ok :
    finalOK (runWide bank 550 ⟨1268211047430629496423,1268212001162709749378,22942418252360,22942423784858,p0038,true⟩)
      1270516948700128331482 1270517903184477288986 22944415547425 22944421084019 = true := by decide +kernel

end Psi094.Range32.Chunks.C0038
