import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0455
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2027945984,2030043136]. -/
theorem ok :
    finalOK (runWide bank 967 ⟨2229754279701054453070,2229755558628645866106,23562850087477,23562857328008,p0455,true⟩)
      2232055377071863339978 2232056656820537944323 23563986531716 23563993776343 = true := by decide +kernel

end Psi094.Range32.Chunks.C0455
