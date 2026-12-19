import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0614
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2361393152,2363490304]. -/
theorem ok :
    finalOK (runWide bank 1126 ⟨2596373991538779204216,2596375406826067887144,23730226559706,23730234451501,p0614,true⟩)
      2598682479842420472486 2598683896005349305234 23731202599915 23731210495806 = true := by decide +kernel

end Psi094.Range32.Chunks.C0614
