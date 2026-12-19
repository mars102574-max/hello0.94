import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0277
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1654652928,1656750080]. -/
theorem ok :
    finalOK (runWide bank 789 ⟨1819308011916732926361,1819309147801030108411,23339174376521,23339180887964,p0277,true⟩)
      1821612742456154198853 1821613879120748225089 23340567043312 23340573558851 = true := by decide +kernel

end Psi094.Range32.Chunks.C0277
