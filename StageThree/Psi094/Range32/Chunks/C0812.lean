import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0812
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2776629248,2778726400]. -/
theorem ok :
    finalOK (runWide bank 1324 ⟨3052932231144489725060,3052933832005478129427,23908331535255,23908340238058,p0812,true⟩)
      3055238456756611969017 3055240058648469857822 23909161666393 23909170373292 = true := by decide +kernel

end Psi094.Range32.Chunks.C0812
