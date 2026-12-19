import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0531
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2187329536,2189426688]. -/
theorem ok :
    finalOK (runWide bank 1043 ⟨2404990034372763586748,2404991377264439662118,23646036740049,23646044291876,p0531,true⟩)
      2407293564281264335367 2407294908027359307304 23647090414754 23647097970677 = true := by decide +kernel

end Psi094.Range32.Chunks.C0531
