import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0818
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2789212160,2791309312]. -/
theorem ok :
    finalOK (runWide bank 1330 ⟨3066769601104811266593,3066771207894935514600,23913302946744,23913311674123,p0818,true⟩)
      3069073568051158432274 3069075175837075984647 23914129334324 23914138065799 = true := by decide +kernel

end Psi094.Range32.Chunks.C0818
