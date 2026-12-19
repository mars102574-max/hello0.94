import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0520
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2164260864,2166358016]. -/
theorem ok :
    finalOK (runWide bank 1032 ⟨2379625563305621524960,2379626896794736940341,23634379180839,23634386687610,p0520,true⟩)
      2381932767911743045283 2381934102243906253072 23635444081165 23635451592032 = true := by decide +kernel

end Psi094.Range32.Chunks.C0520
