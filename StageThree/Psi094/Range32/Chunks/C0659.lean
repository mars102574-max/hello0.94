import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0659
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2455764992,2457862144]. -/
theorem ok :
    finalOK (runWide bank 1171 ⟨2700135474806225706947,2700136930632159731491,23773312535597,23773320611712,p0659,true⟩)
      2702439807978367166050 2702441264695083568031 23774251083743 23774259163954 = true := by decide +kernel

end Psi094.Range32.Chunks.C0659
