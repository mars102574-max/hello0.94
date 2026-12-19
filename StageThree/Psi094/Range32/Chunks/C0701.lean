import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0701
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2543845376,2545942528]. -/
theorem ok :
    finalOK (runWide bank 1213 ⟨2796992236355999578017,2796993730910628203330,23812057634281,23812065882428,p0701,true⟩)
      2799295775331257938799 2799297270792831157486 23812963698581 23812971950824 = true := by decide +kernel

end Psi094.Range32.Chunks.C0701
