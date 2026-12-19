import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0634
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2403336192,2405433344]. -/
theorem ok :
    finalOK (runWide bank 1146 ⟨2642488295697786954950,2642489728846279991450,23749584615927,23749592589642,p0634,true⟩)
      2644792241890259947534 2644793675970093758909 23750543629645 23750551607456 = true := by decide +kernel

end Psi094.Range32.Chunks.C0634
