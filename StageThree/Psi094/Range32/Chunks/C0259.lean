import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0259
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1616904192,1619001344]. -/
theorem ok :
    finalOK (runWide bank 771 ⟨1777807833729857891395,1777808955615360219786,23313799935339,23313806373054,p0259,true⟩)
      1780111610585080488846 1780112733245903249260 23315225094775 23315231536586 = true := by decide +kernel

end Psi094.Range32.Chunks.C0259
