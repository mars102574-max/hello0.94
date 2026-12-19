import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0771
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2690646016,2692743168]. -/
theorem ok :
    finalOK (runWide bank 1283 ⟨2958407606580036447394,2958409167548848091666,23873744980631,23873753515498,p0771,true⟩)
      2960713827795291412317 2960715389669572572468 23874601629506 23874610168469 = true := by decide +kernel

end Psi094.Range32.Chunks.C0771
