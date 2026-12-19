import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0101
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1285554176,1287651328]. -/
theorem ok :
    finalOK (runWide bank 613 ⟨1413474968482118452970,1413475969657290898693,23061656487998,23061662278544,p0101,true⟩)
      1415784533075594314333 1415785535006182507543 23063448681227 23063454475869 = true := by decide +kernel

end Psi094.Range32.Chunks.C0101
