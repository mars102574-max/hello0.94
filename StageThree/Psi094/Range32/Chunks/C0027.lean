import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0027
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1130364928,1132462080]. -/
theorem ok :
    finalOK (runWide bank 539 ⟨1242861147830905433626,1242862093291966537709,22920205160255,22920210647697,p0027,true⟩)
      1245166713554091182137 1245167659767495595658 22922243178793 22922248670331 = true := by decide +kernel

end Psi094.Range32.Chunks.C0027
