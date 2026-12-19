import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0845
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2845835264,2847932416]. -/
theorem ok :
    finalOK (runWide bank 1357 ⟨3129026326075221215208,3129027959872509593893,23935400253097,23935409091068,p0845,true⟩)
      3131335341273961622826 3131336976085982310503 23936210204183 23936219046250 = true := by decide +kernel

end Psi094.Range32.Chunks.C0845
