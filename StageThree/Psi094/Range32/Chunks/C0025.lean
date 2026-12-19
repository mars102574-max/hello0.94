import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0025
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1126170624,1128267776]. -/
theorem ok :
    finalOK (runWide bank 537 ⟨1238252408793520189058,1238253352750597582137,22916117755191,22916123234441,p0025,true⟩)
      1240557529297647824747 1240558474006974394511 22918163357079 22918168840425 = true := by decide +kernel

end Psi094.Range32.Chunks.C0025
