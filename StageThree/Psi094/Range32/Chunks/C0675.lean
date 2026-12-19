import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0675
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2489319424,2491416576]. -/
theorem ok :
    finalOK (runWide bank 1187 ⟨2737032101611051693076,2737033572127340434062,23788234007189,23788242148840,p0675,true⟩)
      2739331255414489146576 2739332726805248869624 23789159909596 23789168055343 = true := by decide +kernel

end Psi094.Range32.Chunks.C0675
