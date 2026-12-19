import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0725
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2594177024,2596274176]. -/
theorem ok :
    finalOK (runWide bank 1237 ⟨2852354882496250659690,2852356399386480999616,23833599722812,23833608069263,p0725,true⟩)
      2854663054677927510138 2854664572486740936199 23834488214895 23834496565442 = true := by decide +kernel

end Psi094.Range32.Chunks.C0725
