import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0892
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2944401408,2946498560]. -/
theorem ok :
    finalOK (runWide bank 1404 ⟨3237416142268087665733,3237417823714893159106,23972837334746,23972846365229,p0892,true⟩)
      3239719514024169965159 3239721196514257468214 23973620181638 23973629216217 = true := by decide +kernel

end Psi094.Range32.Chunks.C0892
