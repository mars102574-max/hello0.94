import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0624
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2382364672,2384461824]. -/
theorem ok :
    finalOK (runWide bank 1136 ⟨2619432918702757618692,2619434342907543746530,23739948189861,23739956122616,p0624,true⟩)
      2621744370201635087105 2621745795318446448362 23740915641918 23740923578769 = true := by decide +kernel

end Psi094.Range32.Chunks.C0624
