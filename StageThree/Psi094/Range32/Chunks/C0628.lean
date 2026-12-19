import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0628
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2390753280,2392850432]. -/
theorem ok :
    finalOK (runWide bank 1140 ⟨2628659915484045694295,2628661343301256281602,23743812900997,23743820850136,p0628,true⟩)
      2630967682777327539605 2630969111475007762235 23744776959958 23744784913193 = true := by decide +kernel

end Psi094.Range32.Chunks.C0628
