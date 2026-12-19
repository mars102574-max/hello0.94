import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0822
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2797600768,2799697920]. -/
theorem ok :
    finalOK (runWide bank 1334 ⟨3075991885222708536053,3075993496008337487639,23916604776914,23916613520677,p0822,true⟩)
      3078296241880201576538 3078297853664343403569 23917428687491 23917437435350 = true := by decide +kernel

end Psi094.Range32.Chunks.C0822
