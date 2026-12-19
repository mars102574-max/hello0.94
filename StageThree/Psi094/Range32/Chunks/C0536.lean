import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0536
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2197815296,2199912448]. -/
theorem ok :
    finalOK (runWide bank 1048 ⟨2416521905379030692456,2416523252570721493990,23651295044975,23651302617282,p0536,true⟩)
      2418823156349668744123 2418824504396944149509 23652343694986 23652351271389 = true := by decide +kernel

end Psi094.Range32.Chunks.C0536
