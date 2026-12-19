import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0221
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1537212416,1539309568]. -/
theorem ok :
    finalOK (runWide bank 733 ⟨1690194699377861607745,1690195791881910452336,23258227741288,23258234023355,p0221,true⟩)
      1692495954131655638016 1692497047404343396965 23259726733316 23259733019479 = true := by decide +kernel

end Psi094.Range32.Chunks.C0221
