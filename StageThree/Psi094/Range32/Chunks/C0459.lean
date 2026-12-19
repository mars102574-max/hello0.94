import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0459
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2036334592,2038431744]. -/
theorem ok :
    finalOK (runWide bank 971 ⟨2238976513429339645011,2238977795660287428712,23567388833651,23567396090566,p0459,true⟩)
      2241279809585239441711 2241281092655901204893 23568520598740 23568527859751 = true := by decide +kernel

end Psi094.Range32.Chunks.C0459
