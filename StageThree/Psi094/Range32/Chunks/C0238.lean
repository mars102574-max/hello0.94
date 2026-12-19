import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0238
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1572864000,1574961152]. -/
theorem ok :
    finalOK (runWide bank 750 ⟨1729378622428046298038,1729379728052407016372,23283436772307,23283443124006,p0238,true⟩)
      1731687243950259950417 1731688350348152073544 23284901809729 23284908165524 = true := by decide +kernel

end Psi094.Range32.Chunks.C0238
