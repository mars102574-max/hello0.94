import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0042
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1161822208,1163919360]. -/
theorem ok :
    finalOK (runWide bank 554 ⟨1277436573675394067212,1277437530417118867256,22950385755499,22950391304381,p0042,true⟩)
      1279744060469793451103 1279745017981460861989 22952368642617 22952374195595 = true := by decide +kernel

end Psi094.Range32.Chunks.C0042
