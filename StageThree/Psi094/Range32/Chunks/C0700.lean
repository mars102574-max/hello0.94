import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0700
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2541748224,2543845376]. -/
theorem ok :
    finalOK (runWide bank 1212 ⟨2794689940060894581469,2794691433686314385385,23811150822710,23811159066761,p0700,true⟩)
      2796992236355999578017 2796993730910628203330 23812057634281 23812065882428 = true := by decide +kernel

end Psi094.Range32.Chunks.C0700
