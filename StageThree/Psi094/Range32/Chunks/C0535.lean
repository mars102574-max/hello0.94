import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0535
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2195718144,2197815296]. -/
theorem ok :
    finalOK (runWide bank 1047 ⟨2414214240649633552690,2414215586974397777760,23650245393863,23650252962074,p0535,true⟩)
      2416521905379030692456 2416523252570721493990 23651295044975 23651302617282 = true := by decide +kernel

end Psi094.Range32.Chunks.C0535
