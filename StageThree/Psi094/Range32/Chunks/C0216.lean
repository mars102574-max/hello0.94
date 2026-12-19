import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0216
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1526726656,1528823808]. -/
theorem ok :
    finalOK (runWide bank 728 ⟨1678662604046092604922,1678663692705074095173,23250701972732,23250708234319,p0216,true⟩)
      1680971206193169136744 1680972295621529410924 23252211252999 23252217518682 = true := by decide +kernel

end Psi094.Range32.Chunks.C0216
