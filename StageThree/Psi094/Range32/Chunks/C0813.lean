import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0813
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2778726400,2780823552]. -/
theorem ok :
    finalOK (runWide bank 1325 ⟨3055238456756611969017,3055240058648469857822,23909161666393,23909170373292,p0813,true⟩)
      3057543997316105317807 3057545600239348705744 23909991171255 23909999882250 = true := by decide +kernel

end Psi094.Range32.Chunks.C0813
