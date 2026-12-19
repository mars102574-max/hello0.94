import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0946
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (3057647616,3059744768]. -/
theorem ok :
    finalOK (runWide bank 1458 ⟨3361909713150289920398,3361911451472521723168,24014333140012,24014342391679,p0946,true⟩)
      3364215809717286312860 3364217549060423800176 24015087002410 24015096258173 = true := by decide +kernel

end Psi094.Range32.Chunks.C0946
