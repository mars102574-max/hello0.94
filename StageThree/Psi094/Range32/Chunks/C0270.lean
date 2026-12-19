import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0270
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1639972864,1642070016]. -/
theorem ok :
    finalOK (runWide bank 782 ⟨1803181718265358278172,1803182848701465339724,23329376002201,23329382484972,p0270,true⟩)
      1805489051268545474367 1805490182484262838226 23330781127384 23330787614251 = true := by decide +kernel

end Psi094.Range32.Chunks.C0270
