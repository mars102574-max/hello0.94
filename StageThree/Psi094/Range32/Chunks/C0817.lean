import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0817
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2787115008,2789212160]. -/
theorem ok :
    finalOK (runWide bank 1329 ⟨3064462975776533301127,3064464581608672388286,23912475937584,23912484660867,p0817,true⟩)
      3066769601104811266593 3066771207894935514600 23913302946744 23913311674123 = true := by decide +kernel

end Psi094.Range32.Chunks.C0817
