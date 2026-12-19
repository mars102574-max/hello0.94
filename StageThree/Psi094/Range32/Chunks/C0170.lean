import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0170
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1430257664,1432354816]. -/
theorem ok :
    finalOK (runWide bank 682 ⟨1572580206415794401224,1572581259879362835471,23178935431263,23178941504433,p0170,true⟩)
      1574886022702343724049 1574887076926900010356 23180546435196 23180552512462 = true := by decide +kernel

end Psi094.Range32.Chunks.C0170
