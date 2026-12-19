import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0537
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2199912448,2202009600]. -/
theorem ok :
    finalOK (runWide bank 1049 ⟨2418823156349668744123,2418824504396944149509,23652343694986,23652351271389,p0537,true⟩)
      2421128920614237163430 2421130269509578088585 23653391345804 23653398926303 = true := by decide +kernel

end Psi094.Range32.Chunks.C0537
