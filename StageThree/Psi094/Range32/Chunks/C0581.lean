import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0581
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2292187136,2294284288]. -/
theorem ok :
    finalOK (runWide bank 1093 ⟨2520301076775306303211,2520302462955718996242,23697521304029,23697529060656,p0581,true⟩)
      2522608114922793252461 2522609501966550493090 23698526799591 23698534560314 = true := by decide +kernel

end Psi094.Range32.Chunks.C0581
