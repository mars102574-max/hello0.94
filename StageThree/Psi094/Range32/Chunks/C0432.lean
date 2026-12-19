import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0432
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1979711488,1981808640]. -/
theorem ok :
    finalOK (runWide bank 944 ⟨2176707631082381684457,2176708890960520288330,23536382326866,23536389473189,p0432,true⟩)
      2179016195352058372565 2179017456056376461567 23537546445324 23537553595743 = true := by decide +kernel

end Psi094.Range32.Chunks.C0432
