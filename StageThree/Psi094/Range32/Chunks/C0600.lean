import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0600
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2332033024,2334130176]. -/
theorem ok :
    finalOK (runWide bank 1112 ⟨2564102691089610735878,2564104093934926413771,23716470232469,23716478066920,p0600,true⟩)
      2566409569072054246670 2566410972801259218554 23717458555469 23717466394016 = true := by decide +kernel

end Psi094.Range32.Chunks.C0600
