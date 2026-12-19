import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0096
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1275068416,1277165568]. -/
theorem ok :
    finalOK (runWide bank 608 ⟨1401948572464327988364,1401949569870434137102,23052651439144,23052657209210,p0096,true⟩)
      1404254481189586353368 1404255479349571151151 23054458358749 23054464132911 = true := by decide +kernel

end Psi094.Range32.Chunks.C0096
