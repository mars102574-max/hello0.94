import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0167
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1423966208,1426063360]. -/
theorem ok :
    finalOK (runWide bank 679 ⟨1565662549825350285207,1565663601006204886286,23174088208227,23174094269109,p0167,true⟩)
      1567968811365123585700 1567969863306730307686 23175706324752 23175712389730 = true := by decide +kernel

end Psi094.Range32.Chunks.C0167
