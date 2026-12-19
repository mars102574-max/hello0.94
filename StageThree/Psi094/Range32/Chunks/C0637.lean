import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0637
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2409627648,2411724800]. -/
theorem ok :
    finalOK (runWide bank 1149 ⟨2649403061404473259843,2649404497265874942234,23752459151309,23752467137312,p0637,true⟩)
      2651710659258322835923 2651712096020477647552 23753415662161 23753423652260 = true := by decide +kernel

end Psi094.Range32.Chunks.C0637
