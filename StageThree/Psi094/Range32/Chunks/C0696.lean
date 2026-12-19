import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0696
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2533359616,2535456768]. -/
theorem ok :
    finalOK (runWide bank 1208 ⟨2785460727732765238164,2785462217638708877232,23807516079003,23807524306670,p0696,true⟩)
      2787765172585156613135 2787766663419101192817 23808425892028 23808434123791 = true := by decide +kernel

end Psi094.Range32.Chunks.C0696
