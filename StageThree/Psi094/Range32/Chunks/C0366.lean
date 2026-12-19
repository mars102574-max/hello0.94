import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0366
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1841299456,1843396608]. -/
theorem ok :
    finalOK (runWide bank 878 ⟨2024535559262437568728,2024536765534353659889,23456690320351,23456697196338,p0366,true⟩)
      2026841859165937436270 2026843066239333990015 23457941897032 23457948777115 = true := by decide +kernel

end Psi094.Range32.Chunks.C0366
