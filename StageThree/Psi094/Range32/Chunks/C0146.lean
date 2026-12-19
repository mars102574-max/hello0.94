import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0146
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1379926016,1382023168]. -/
theorem ok :
    finalOK (runWide bank 658 ⟨1517242577617200969158,1517243612831459056949,23139545785232,23139551760098,p0146,true⟩)
      1519549743005523296550 1519550778978442807364 23141215504739 23141221483701 = true := by decide +kernel

end Psi094.Range32.Chunks.C0146
