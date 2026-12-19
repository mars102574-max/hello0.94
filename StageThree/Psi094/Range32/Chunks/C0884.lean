import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0884
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2927624192,2929721344]. -/
theorem ok :
    finalOK (runWide bank 1396 ⟨3218964763846753020915,3218966437256982201114,23966554412347,23966563410062,p0884,true⟩)
      3221272768920749528518 3221274443321254401441 23967341743878 23967350745689 = true := by decide +kernel

end Psi094.Range32.Chunks.C0884
