import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0532
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2189426688,2191523840]. -/
theorem ok :
    finalOK (runWide bank 1044 ⟨2407293564281264335367,2407294908027359307304,23647090414754,23647097970677,p0532,true⟩)
      2409600389262895312289 2409601733865076534373 23648143080671 23648150640690 = true := by decide +kernel

end Psi094.Range32.Chunks.C0532
