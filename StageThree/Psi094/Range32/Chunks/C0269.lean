import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0269
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1637875712,1639972864]. -/
theorem ok :
    finalOK (runWide bank 781 ⟨1800879271559378014862,1800880401216896228691,23327969079024,23327975557699,p0269,true⟩)
      1803181718265358278172 1803182848701465339724 23329376002201 23329382484972 = true := by decide +kernel

end Psi094.Range32.Chunks.C0269
