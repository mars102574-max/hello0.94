import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0084
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1249902592,1251999744]. -/
theorem ok :
    finalOK (runWide bank 596 ⟨1374271968032287471506,1374272956394433310611,23030733563286,23030739284200,p0084,true⟩)
      1376579555466264253311 1376580544582172111085 23032576833445 23032582558455 = true := by decide +kernel

end Psi094.Range32.Chunks.C0084
