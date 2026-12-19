import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0705
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2552233984,2554331136]. -/
theorem ok :
    finalOK (runWide bank 1217 ⟨2806219634339936604858,2806221132576893567538,23815677420138,23815685684669,p0705,true⟩)
      2808524797456287525561 2808526296626212230005 23816580507624 23816588776251 = true := by decide +kernel

end Psi094.Range32.Chunks.C0705
