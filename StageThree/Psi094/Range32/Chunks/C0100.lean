import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0100
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1283457024,1285554176]. -/
theorem ok :
    finalOK (runWide bank 612 ⟨1411172044331353853019,1411173044753331165531,23059861368728,23059867155178,p0100,true⟩)
      1413474968482118452970 1413475969657290898693 23061656487998 23061662278544 = true := by decide +kernel

end Psi094.Range32.Chunks.C0100
