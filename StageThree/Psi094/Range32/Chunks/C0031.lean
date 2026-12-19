import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0031
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1138753536,1140850688]. -/
theorem ok :
    finalOK (runWide bank 543 ⟨1252073313415875791604,1252074261882906309250,22928334666281,22928340170107,p0031,true⟩)
      1254379157107466638431 1254380106326836234947 22930357685557 22930363193479 = true := by decide +kernel

end Psi094.Range32.Chunks.C0031
