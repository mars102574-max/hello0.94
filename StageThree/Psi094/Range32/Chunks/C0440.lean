import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0440
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1996488704,1998585856]. -/
theorem ok :
    finalOK (runWide bank 952 ⟨2195155452982807669525,2195156719503569770401,23545660945370,23545668124461,p0440,true⟩)
      2197458039580570852198 2197459306933079921105 23546815286422 23546822469609 = true := by decide +kernel

end Psi094.Range32.Chunks.C0440
