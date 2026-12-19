import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0387
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1885339648,1887436800]. -/
theorem ok :
    finalOK (runWide bank 899 ⟨2072937883470073751005,2072939106620814029120,23482678822393,23482685784396,p0387,true⟩)
      2075242040393677938446 2075243264351012806646 23483901179299 23483908145398 = true := by decide +kernel

end Psi094.Range32.Chunks.C0387
