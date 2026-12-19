import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0660
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2457862144,2459959296]. -/
theorem ok :
    finalOK (runWide bank 1172 ⟨2702439807978367166050,2702441264695083568031,23774251083743,23774259163954,p0660,true⟩)
      2704743804103772009975 2704745261711602089416 23775188831418 23775196915725 = true := by decide +kernel

end Psi094.Range32.Chunks.C0660
