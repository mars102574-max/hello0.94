import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0144
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1375731712,1377828864]. -/
theorem ok :
    finalOK (runWide bank 656 ⟨1512633906786620736325,1512634940485749315829,23136198719968,23136204686642,p0144,true⟩)
      1514938332281230207075 1514939366737898485576 23137873526222 23137879496992 = true := by decide +kernel

end Psi094.Range32.Chunks.C0144
