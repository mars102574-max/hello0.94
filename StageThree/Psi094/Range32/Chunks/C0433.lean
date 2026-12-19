import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0433
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1981808640,1983905792]. -/
theorem ok :
    finalOK (runWide bank 945 ⟨2179016195352058372565,2179017456056376461567,23537546445324,23537553595743,p0433,true⟩)
      2181318277140963416486 2181319538722707714265 23538709332554 23538716487069 = true := by decide +kernel

end Psi094.Range32.Chunks.C0433
