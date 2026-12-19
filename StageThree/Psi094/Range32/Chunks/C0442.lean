import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0442
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2000683008,2002780160]. -/
theorem ok :
    finalOK (runWide bank 954 ⟨2199762069447742422902,2199763337618333630408,23547968416837,23547975604120,p0442,true⟩)
      2202076208357826085425 2202077477355238616681 23549120339150 23549127530529 = true := by decide +kernel

end Psi094.Range32.Chunks.C0442
