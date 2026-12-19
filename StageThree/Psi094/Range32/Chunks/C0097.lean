import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0097
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1277165568,1279262720]. -/
theorem ok :
    finalOK (runWide bank 609 ⟨1404254481189586353368,1404255479349571151151,23054458358749,23054464132911,p0097,true⟩)
      1406561942342787081979 1406562941257235493515 23056262313744 23056268092002 = true := by decide +kernel

end Psi094.Range32.Chunks.C0097
