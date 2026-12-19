import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0508
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2139095040,2141192192]. -/
theorem ok :
    finalOK (runWide bank 1020 ⟨2351941058163293125996,2351942381451775277055,23621519273303,23621526730922,p0508,true⟩)
      2354253126134484061256 2354254450279830747090 23622596695776 23622604157491 = true := by decide +kernel

end Psi094.Range32.Chunks.C0508
