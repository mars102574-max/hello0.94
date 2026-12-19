import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0959
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (3084910592,3087007744]. -/
theorem ok :
    finalOK (runWide bank 1471 ⟨3391898705726826012811,3391900457812243435505,24024093263634,24024102568549,p0959,true⟩)
      3394205306755112041271 3394207059868340396760 24024840465991 24024849775002 = true := by decide +kernel

end Psi094.Range32.Chunks.C0959
