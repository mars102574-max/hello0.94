import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0841
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2837446656,2839543808]. -/
theorem ok :
    finalOK (runWide bank 1353 ⟨3119807501768696541668,3119809131563242659207,23932154469022,23932163290609,p0841,true⟩)
      3122112243146901525758 3122113873994085981741 23932966813764 23932975639447 = true := by decide +kernel

end Psi094.Range32.Chunks.C0841
