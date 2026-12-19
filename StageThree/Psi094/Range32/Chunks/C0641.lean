import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0641
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2418016256,2420113408]. -/
theorem ok :
    finalOK (runWide bank 1153 ⟨2658621336545324785794,2658622776024938809870,23756280212146,23756288214533,p0641,true⟩)
      2660931847330079299530 2660933287713341161232 23757233406088 23757241412571 = true := by decide +kernel

end Psi094.Range32.Chunks.C0641
