import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0743
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2631925760,2634022912]. -/
theorem ok :
    finalOK (runWide bank 1255 ⟨2893855600348953144607,2893857134197996605474,23849483754807,23849492174986,p0743,true⟩)
      2896161526009100000263 2896163060787349399983 23850359508601 23850367932876 = true := by decide +kernel

end Psi094.Range32.Chunks.C0743
