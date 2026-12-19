import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0041
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1159725056,1161822208]. -/
theorem ok :
    finalOK (runWide bank 553 ⟨1275126480048322814102,1275127436036437562187,22948399285920,22948404830706,p0041,true⟩)
      1277436573675394067212 1277437530417118867256 22950385755499 22950391304381 = true := by decide +kernel

end Psi094.Range32.Chunks.C0041
