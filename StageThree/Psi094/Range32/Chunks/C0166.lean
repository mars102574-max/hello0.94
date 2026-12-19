import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0166
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1421869056,1423966208]. -/
theorem ok :
    finalOK (runWide bank 678 ⟨1563356217752387806329,1563357268172593277715,23172467706845,23172473763631,p0166,true⟩)
      1565662549825350285207 1565663601006204886286 23174088208227 23174094269109 = true := by decide +kernel

end Psi094.Range32.Chunks.C0166
