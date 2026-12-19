import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0026
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1128267776,1130364928]. -/
theorem ok :
    finalOK (runWide bank 538 ⟨1240557529297647824747,1240558474006974394511,22918163357079,22918168840425,p0026,true⟩)
      1242861147830905433626 1242862093291966537709 22920205160255 22920210647697 = true := by decide +kernel

end Psi094.Range32.Chunks.C0026
