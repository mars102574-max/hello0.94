import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0619
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2371878912,2373976064]. -/
theorem ok :
    finalOK (runWide bank 1131 ⟨2607905158458709066601,2607906578184161971458,23735098119359,23735106031634,p0619,true⟩)
      2610213443909679200189 2610214864497085647946 23736069846518 23736077762889 = true := by decide +kernel

end Psi094.Range32.Chunks.C0619
