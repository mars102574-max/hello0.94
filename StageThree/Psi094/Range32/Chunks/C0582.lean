import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0582
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2294284288,2296381440]. -/
theorem ok :
    finalOK (runWide bank 1094 ⟨2522608114922793252461,2522609501966550493090,23698526799591,23698534560314,p0582,true⟩)
      2524918126417094523924 2524919514352616536953 23699531376460 23699539141279 = true := by decide +kernel

end Psi094.Range32.Chunks.C0582
