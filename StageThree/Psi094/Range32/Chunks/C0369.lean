import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0369
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1847590912,1849688064]. -/
theorem ok :
    finalOK (runWide bank 881 ⟨2031451238190787301948,2031452446871956412563,23460440784439,23460447672714,p0369,true⟩)
      2033752064679978373795 2033753274161549216807 23461688101624 23461694993995 = true := by decide +kernel

end Psi094.Range32.Chunks.C0369
