import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0425
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1965031424,1967128576]. -/
theorem ok :
    finalOK (runWide bank 937 ⟨2160561238477969112215,2160562492544103448560,23528198803143,23528205920794,p0425,true⟩)
      2162864388828050942726 2162865643707506961078 23529371613711 23529378735458 = true := by decide +kernel

end Psi094.Range32.Chunks.C0425
