import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0219
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1533018112,1535115264]. -/
theorem ok :
    finalOK (runWide bank 731 ⟨1685584239465063452111,1685585330431373120258,23255223612400,23255229886275,p0219,true⟩)
      1687889499609674981074 1687890591344774079684 23256726702849 23256732980820 = true := by decide +kernel

end Psi094.Range32.Chunks.C0219
