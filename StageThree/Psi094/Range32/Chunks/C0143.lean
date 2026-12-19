import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0143
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1373634560,1375731712]. -/
theorem ok :
    finalOK (runWide bank 655 ⟨1510332320301779068000,1510333353244487702442,23134521358700,23134527321278,p0143,true⟩)
      1512633906786620736325 1512634940485749315829 23136198719968 23136204686642 = true := by decide +kernel

end Psi094.Range32.Chunks.C0143
