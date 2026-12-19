import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0672
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2483027968,2485125120]. -/
theorem ok :
    finalOK (runWide bank 1184 ⟨2730117504300457401865,2730118972066461551931,23785451612503,23785459741866,p0672,true⟩)
      2732427045369667439277 2732428514053692669106 23786379859960 23786387993419 = true := by decide +kernel

end Psi094.Range32.Chunks.C0672
