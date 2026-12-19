import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0454
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2025848832,2027945984]. -/
theorem ok :
    finalOK (runWide bank 966 ⟨2227448722385758096266,2227450000491005027440,23561712467398,23561719703833,p0454,true⟩)
      2229754279701054453070 2229755558628645866106 23562850087477 23562857328008 = true := by decide +kernel

end Psi094.Range32.Chunks.C0454
