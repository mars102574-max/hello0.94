import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0712
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2566914048,2569011200]. -/
theorem ok :
    finalOK (runWide bank 1224 ⟨2822370375702940168633,2822371880465848679923,23821983510837,23821991804040,p0712,true⟩)
      2824676220391195991863 2824677726090945588535 23822881435697 23822889732996 = true := by decide +kernel

end Psi094.Range32.Chunks.C0712
