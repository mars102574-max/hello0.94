import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0919
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (3001024512,3003121664]. -/
theorem ok :
    finalOK (runWide bank 1431 ⟨3299655201246404867683,3299656911248613382674,23993780984678,23993790125753,p0919,true⟩)
      3301958041154788391774 3301959752218697879234 23994549065981 23994558211152 = true := by decide +kernel

end Psi094.Range32.Chunks.C0919
