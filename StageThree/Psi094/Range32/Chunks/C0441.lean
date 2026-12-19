import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0441
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1998585856,2000683008]. -/
theorem ok :
    finalOK (runWide bank 953 ⟨2197458039580570852198,2197459306933079921105,23546815286422,23546822469609,p0441,true⟩)
      2199762069447742422902 2199763337618333630408 23547968416837 23547975604120 = true := by decide +kernel

end Psi094.Range32.Chunks.C0441
