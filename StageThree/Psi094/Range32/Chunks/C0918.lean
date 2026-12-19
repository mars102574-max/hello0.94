import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0918
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2998927360,3001024512]. -/
theorem ok :
    finalOK (runWide bank 1430 ⟨3297350479573442110567,3297352188457996326496,23993012366444,23993021503423,p0918,true⟩)
      3299655201246404867683 3299656911248613382674 23993780984678 23993790125753 = true := by decide +kernel

end Psi094.Range32.Chunks.C0918
