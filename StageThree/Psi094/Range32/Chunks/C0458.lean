import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0458
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2034237440,2036334592]. -/
theorem ok :
    finalOK (runWide bank 970 ⟨2236672715274949367078,2236673996677443752293,23566255902386,23566263155205,p0458,true⟩)
      2238976513429339645011 2238977795660287428712 23567388833651 23567396090566 = true := by decide +kernel

end Psi094.Range32.Chunks.C0458
