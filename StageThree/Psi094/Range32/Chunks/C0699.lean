import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0699
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2539651072,2541748224]. -/
theorem ok :
    finalOK (runWide bank 1211 ⟨2792379981025073629910,2792381473741829204802,23810243262646,23810251502601,p0699,true⟩)
      2794689940060894581469 2794691433686314385385 23811150822710 23811159066761 = true := by decide +kernel

end Psi094.Range32.Chunks.C0699
