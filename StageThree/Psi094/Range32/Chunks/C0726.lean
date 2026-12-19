import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0726
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2596274176,2598371328]. -/
theorem ok :
    finalOK (runWide bank 1238 ⟨2854663054677927510138,2854664572486740936199,23834488214895,23834496565442,p0726,true⟩)
      2856969215425889089310 2856970734205170021013 23835375989580 23835384344223 = true := by decide +kernel

end Psi094.Range32.Chunks.C0726
