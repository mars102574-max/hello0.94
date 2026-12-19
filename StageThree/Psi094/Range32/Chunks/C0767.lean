import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0767
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2682257408,2684354560]. -/
theorem ok :
    finalOK (runWide bank 1279 ⟨2949185435628622809434,2949186992664455229590,23870311695188,23870320213671,p0767,true⟩)
      2951485095073349500093 2951486653073430892672 23871171022138 23871179544717 = true := by decide +kernel

end Psi094.Range32.Chunks.C0767
