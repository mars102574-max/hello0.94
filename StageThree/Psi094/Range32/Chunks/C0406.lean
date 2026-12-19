import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0406
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1925185536,1927282688]. -/
theorem ok :
    finalOK (runWide bank 918 ⟨2116746407083462402782,2116747645622818674274,23505674363897,23505681403724,p0406,true⟩)
      2119049857254939451138 2119051096606193772849 23506871435177 23506878479100 = true := by decide +kernel

end Psi094.Range32.Chunks.C0406
