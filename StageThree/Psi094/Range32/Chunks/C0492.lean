import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0492
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2105540608,2107637760]. -/
theorem ok :
    finalOK (runWide bank 1004 ⟨2315071801924721729046,2315073111730387135477,23604135360702,23604142752785,p0492,true⟩)
      2317375477312145436666 2317376787957884050211 23605229944752 23605237340931 = true := by decide +kernel

end Psi094.Range32.Chunks.C0492
