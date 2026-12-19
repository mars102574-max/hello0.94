import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0318
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1740636160,1742733312]. -/
theorem ok :
    finalOK (runWide bank 830 ⟨1913849216533108732110,1913850384594697781095,23394874882452,23394881561831,p0318,true⟩)
      1916155478319035183107 1916156647169780305321 23396198796098 23396205479573 = true := by decide +kernel

end Psi094.Range32.Chunks.C0318
