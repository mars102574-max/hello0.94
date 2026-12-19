import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0658
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2453667840,2455764992]. -/
theorem ok :
    finalOK (runWide bank 1170 ⟨2697826644400791110218,2697828099296832299691,23772373185613,23772381257632,p0658,true⟩)
      2700135474806225706947 2700136930632159731491 23773312535597 23773320611712 = true := by decide +kernel

end Psi094.Range32.Chunks.C0658
